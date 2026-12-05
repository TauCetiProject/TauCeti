/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.CategoryTheory.GradedObject.Veronese
public import TauCeti.RingTheory.GradedAlgebra.Veronese.Subalgebra
import TauCeti.AlgebraicGeometry.Modules.Sections

/-!
# Graded sections of the Veronese subalgebra of a graded algebra

Let `A = ⨁ₙ Aₙ` be a graded algebra on a scheme `X`, let `d : ℕ` and let
`A^{(d)} = ⨁ₖ A_{dk}` be its `d`-th Veronese subalgebra (`CategoryTheory.CommMon.veronese`).
Over an open `U` of `X`, the graded ring of sections `⨁ₖ Γ(A_{dk}, U)` of `A^{(d)}` maps to the
graded ring of sections `⨁ₙ Γ(Aₙ, U)` of `A` by placing the degree-`k` summand in degree `d k`.
For `d ≠ 0` this identifies the graded sections of `A^{(d)}` with the Veronese subalgebra of the
graded sections of `A`, degree by degree and compatibly with restriction. This is the
affine-local input for comparing the relative `Proj` of `A^{(d)}` with that of `A`
(Stacks Project, Lemma 0B5J).

## Main declarations

* `CategoryTheory.CommMon.veroneseSectionsAlgHom`: the `Γ(X, U)`-algebra homomorphism
  `⨁ₖ Γ(A_{dk}, U) → ⨁ₙ Γ(Aₙ, U)`, sending the degree-`k` summand to degree `d k` along the
  identification `CategoryTheory.CommMon.veronese_X` of `A^{(d)}_k` with `A_{dk}`;
* `CategoryTheory.CommMon.veroneseSectionsAlgHom_restrictGradedSections`: it commutes with
  restriction of sections;
* `CategoryTheory.CommMon.veroneseSectionsEquiv`: for `d ≠ 0`, the isomorphism of
  `Γ(X, U)`-algebras from `⨁ₖ Γ(A_{dk}, U)` onto the Veronese subalgebra of `⨁ₙ Γ(Aₙ, U)`,
  carrying the degree-`k` summand onto the degree-`k` part of the Veronese grading
  (`veroneseSectionsEquiv_mem_veroneseGrading`);
* `CategoryTheory.CommMon.veroneseSectionsGradedHom`: the degree-preserving ring homomorphism
  underlying this equivalence, commuting with graded restriction.
-/

public section

open CategoryTheory MonoidalCategory Opposite DirectSum AlgebraicGeometry

universe u

noncomputable section

namespace CategoryTheory.CommMon

variable {X : Scheme.{u}} (A : CommMon (GradedObject ℕ X.Modules)) (d : ℕ)

/-- The degree-`k` component of the `d`-th Veronese subalgebra is quasicoherent when the
degree-`d k` component of `A` is. -/
instance isQuasicoherent_veronese_X (k : ℕ) [(A.X (d * k)).IsQuasicoherent] :
    ((A.veronese d).X k).IsQuasicoherent :=
  A.veronese_X d k ▸ inferInstance

variable (U : X.Opens)

/-- Transporting a homogeneous section along an equality of degrees does not change it as an
element of the graded ring of sections. -/
private lemma of_eqToHom_app {m n : ℕ} (h : m = n) (x : Γ(A.X m, U)) :
    DirectSum.of (fun n ↦ Γ(A.X n, U)) n ((eqToHom (congrArg A.X h)).app U x) =
      DirectSum.of (fun n ↦ Γ(A.X n, U)) m x := by
  subst h
  rfl

/-- Placing the unit of the graded sections of the Veronese subalgebra in degree `d · 0` gives the
unit of the graded sections of `A`. -/
private lemma of_veronese_gOne :
    DirectSum.of (fun n ↦ Γ(A.X n, U)) (d * 0) ((eqToHom (A.veronese_X d 0)).app U
        (GradedMonoid.GOne.one (A := fun k ↦ Γ((A.veronese d).X k, U)))) = 1 := by
  rw [sections_gOne_def]
  -- Fold the two applications into the application of the composite before rewriting it.
  -- `rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app]` cannot do this: the
  -- section `ε 1` has type `(sectionsFunctor U).obj (𝟙_ _)`, which is `Γ(𝟙_ _, U)` only after
  -- unfolding `sectionsFunctor`, so `rw` finds no instance of the `comp_apply` pattern.
  change DirectSum.of (fun n ↦ Γ(A.X n, U)) (d * 0)
    (((A.veronese d).toMon.one ≫ eqToHom (A.veronese_X d 0)).app U
      (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U) 1)) = 1
  rw [veronese_one_comp_eqToHom, Mon.veroneseOne_eq]
  calc
    _ = DirectSum.of (fun n ↦ Γ(A.X n, U)) 0
        (A.toMon.one.app U (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U) 1)) :=
      of_eqToHom_app A U (mul_zero d).symm _
    _ = DirectSum.of (fun n ↦ Γ(A.X n, U)) 0
        (GradedMonoid.GOne.one (A := fun n ↦ Γ(A.X n, U))) := by rw [sections_gOne_def]
    _ = 1 := DirectSum.of_zero_one _

/-- Placing the product of homogeneous sections of the Veronese subalgebra in degree `d (i + j)`
gives the product of the sections placed in degrees `d i` and `d j`. -/
private lemma of_veronese_gMul {i j : ℕ} (x : Γ((A.veronese d).X i, U))
    (y : Γ((A.veronese d).X j, U)) :
    DirectSum.of (fun n ↦ Γ(A.X n, U)) (d * (i + j)) ((eqToHom (A.veronese_X d (i + j))).app U
        (GradedMonoid.GMul.mul (A := fun k ↦ Γ((A.veronese d).X k, U)) x y)) =
      DirectSum.of (fun n ↦ Γ(A.X n, U)) (d * i) ((eqToHom (A.veronese_X d i)).app U x) *
        DirectSum.of (fun n ↦ Γ(A.X n, U)) (d * j) ((eqToHom (A.veronese_X d j)).app U y) := by
  rw [sections_gMul_def, DirectSum.of_mul_of, sections_gMul_def]
  -- Fold the transported product into the application of the composite before rewriting it.
  -- As in `of_veronese_gOne`, `rw [← ConcreteCategory.comp_apply]` cannot do this: in `x ⊗ₜ y`
  -- the section `x : Γ(_, U)` is used at type `(sectionsFunctor U).obj _`, which agree only
  -- after unfolding `sectionsFunctor`, so `rw` finds no instance of the `comp_apply` pattern.
  change DirectSum.of (fun n ↦ Γ(A.X n, U)) (d * (i + j))
    ((((A.veronese d).toMon.mul i j ≫ eqToHom (A.veronese_X d (i + j))).app U)
      (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) _ _ (x ⊗ₜ y))) = _
  rw [veronese_mul_comp_eqToHom, Mon.veroneseMul_eq]
  calc
    _ = DirectSum.of (fun n ↦ Γ(A.X n, U)) (d * i + d * j)
        ((A.toMon.mul (d * i) (d * j)).app U
          ((eqToHom (A.veronese_X d i) ⊗ₘ eqToHom (A.veronese_X d j)).app U
            (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) _ _ (x ⊗ₜ y)))) :=
      of_eqToHom_app A U (mul_add d i j).symm _
    _ = _ := by
      apply congrArg (DirectSum.of (fun n ↦ Γ(A.X n, U)) (d * i + d * j))
      apply congrArg ((A.toMon.mul (d * i) (d * j)).app U)
      exact (ConcreteCategory.congr_hom
        (Functor.LaxMonoidal.μ_natural (Scheme.Modules.sectionsFunctor U)
          (eqToHom (A.veronese_X d i)) (eqToHom (A.veronese_X d j))) (x ⊗ₜ y)).symm

/-- The graded ring of sections of the `d`-th Veronese subalgebra maps to the graded ring of
sections of `A`, sending the degree-`k` summand `Γ(A_{dk}, U)` to degree `d k`
(`veroneseSectionsAlgHom_of`). -/
def veroneseSectionsAlgHom :
    (⨁ k, Γ((A.veronese d).X k, U)) →ₐ[Γ(X, U)] ⨁ n, Γ(A.X n, U) :=
  DirectSum.toAlgebra _ _
    (fun k ↦ (DirectSum.lof _ ℕ (fun n ↦ Γ(A.X n, U)) (d * k)).comp
      ((Scheme.Modules.sectionsFunctor U).map (eqToHom (A.veronese_X d k))).hom)
    (of_veronese_gOne A d U) (fun {_ _} x y ↦ of_veronese_gMul A d U x y)

/-- The homomorphism `veroneseSectionsAlgHom` places a homogeneous section of degree `k` of the
Veronese subalgebra in degree `d k`. -/
@[simp]
lemma veroneseSectionsAlgHom_of (k : ℕ)
    (x : Γ((A.veronese d).X k, U)) :
    A.veroneseSectionsAlgHom d U (DirectSum.of (fun k ↦ Γ((A.veronese d).X k, U)) k x) =
      DirectSum.of (fun n ↦ Γ(A.X n, U)) (d * k) ((eqToHom (A.veronese_X d k)).app U x) :=
  (DirectSum.toAlgebra_apply _ _ _ _ _ _).trans (DirectSum.toSemiring_of _ _ _ _ _)

/-- A homogeneous section in degree `d k` lifts along the Veronese sections map by
transporting it back to the degree-`k` component of the Veronese subalgebra. -/
private lemma veroneseSectionsAlgHom_of_inv (k : ℕ) (y : Γ(A.X (d * k), U)) :
    A.veroneseSectionsAlgHom d U
        (DirectSum.of (fun k ↦ Γ((A.veronese d).X k, U)) k
          ((eqToHom (A.veronese_X d k).symm).app U y)) =
      DirectSum.of (fun n ↦ Γ(A.X n, U)) (d * k) y :=
  (A.veroneseSectionsAlgHom_of d U k _).trans
    (congrArg _ (Scheme.Modules.eqToHom_app_eqToHom_symm_app (A.veronese_X d k) U y))

/-- The homomorphism `veroneseSectionsAlgHom` carries the degree-`k` summand of the graded
sections of the Veronese subalgebra into the degree-`d k` summand of the graded sections of
`A`. -/
theorem veroneseSectionsAlgHom_mem_gradedSectionsGrading {k : ℕ}
    {x : ⨁ k, Γ((A.veronese d).X k, U)} (hx : x ∈ (A.veronese d).gradedSectionsGrading U k) :
    A.veroneseSectionsAlgHom d U x ∈ A.gradedSectionsGrading U (d * k) := by
  obtain ⟨y, rfl⟩ := DirectSum.mem_summand.mp hx
  rw [veroneseSectionsAlgHom_of]
  exact A.of_mem_gradedSectionsGrading (d * k) _

/-- The degree-`d k` component of the image of `x` under `veroneseSectionsAlgHom` is the
degree-`k` component of `x`. -/
@[simp]
lemma veroneseSectionsAlgHom_apply_mul (hd : d ≠ 0)
    (x : ⨁ k, Γ((A.veronese d).X k, U)) (k : ℕ) :
    A.veroneseSectionsAlgHom d U x (d * k) = (eqToHom (A.veronese_X d k)).app U (x k) := by
  classical
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
  | of j y =>
    rw [veroneseSectionsAlgHom_of A d U j y]
    obtain rfl | hjk := eq_or_ne j k
    · rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ ((mul_right_injective₀ hd).ne hjk.symm),
        DirectSum.of_eq_of_ne _ _ _ hjk.symm, map_zero]
  | add x y hx hy => rw [map_add, DirectSum.add_apply, DirectSum.add_apply, hx, hy, map_add]

/-- The image of `veroneseSectionsAlgHom` has no component in degrees not divisible by `d`. -/
@[simp]
lemma veroneseSectionsAlgHom_apply_eq_zero_of_not_dvd
    (x : ⨁ k, Γ((A.veronese d).X k, U)) {n : ℕ} (hn : ¬d ∣ n) :
    A.veroneseSectionsAlgHom d U x n = 0 := by
  classical
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, DirectSum.zero_apply]
  | of j y =>
    rw [veroneseSectionsAlgHom_of A d U j y]
    exact DirectSum.of_eq_of_ne _ _ _ fun h ↦ hn (h ▸ dvd_mul_right d j)
  | add x y hx hy => rw [map_add, DirectSum.add_apply, hx, hy, add_zero]

/-- For `d ≠ 0`, `veroneseSectionsAlgHom` is injective. -/
lemma veroneseSectionsAlgHom_injective (hd : d ≠ 0) :
    Function.Injective (A.veroneseSectionsAlgHom d U) := fun x y h ↦
  DFinsupp.ext fun k ↦ by
    have hk := congrArg (fun z ↦ z (d * k)) h
    simp only [veroneseSectionsAlgHom_apply_mul A d U hd] at hk
    rw [← Scheme.Modules.eqToHom_app_eqToHom_symm_app (A.veronese_X d k).symm U (x k), hk,
      Scheme.Modules.eqToHom_app_eqToHom_symm_app]

/-- The image of `veroneseSectionsAlgHom` is the Veronese subalgebra of the graded ring of
sections of `A`. -/
lemma range_veroneseSectionsAlgHom :
    (A.veroneseSectionsAlgHom d U).range =
      TauCeti.GradedAlgebra.veronese (A.gradedSectionsGrading U) d := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    induction x using DirectSum.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | of k y =>
      rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
      exact TauCeti.GradedAlgebra.mem_veronese_of_mem
        (A.veroneseSectionsAlgHom_mem_gradedSectionsGrading d U
          ((A.veronese d).of_mem_gradedSectionsGrading k y))
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  · apply (TauCeti.GradedAlgebra.veronese_le_iff).mpr
    intro k x hx
    obtain ⟨y, rfl⟩ := DirectSum.mem_summand.mp hx
    exact ⟨DirectSum.of (fun k ↦ Γ((A.veronese d).X k, U)) k
      ((eqToHom (A.veronese_X d k).symm).app U y),
      veroneseSectionsAlgHom_of_inv A d U k y⟩

/-- For `d ≠ 0`, the graded ring of sections `⨁ₖ Γ(A_{dk}, U)` of the `d`-th Veronese
subalgebra of `A` is isomorphic, as a `Γ(X, U)`-algebra, to the Veronese subalgebra of the graded
ring of sections `⨁ₙ Γ(Aₙ, U)` of `A`. -/
def veroneseSectionsEquiv (hd : d ≠ 0) :
    (⨁ k, Γ((A.veronese d).X k, U)) ≃ₐ[Γ(X, U)]
      TauCeti.GradedAlgebra.veronese (A.gradedSectionsGrading U) d :=
  (AlgEquiv.ofInjective _ (A.veroneseSectionsAlgHom_injective d U hd)).trans
    (Subalgebra.equivOfEq _ _ (A.range_veroneseSectionsAlgHom d U))

/-- The isomorphism `veroneseSectionsEquiv` is `veroneseSectionsAlgHom` with its codomain
restricted to the Veronese subalgebra. -/
@[simp]
lemma coe_veroneseSectionsEquiv (hd : d ≠ 0)
    (x : ⨁ k, Γ((A.veronese d).X k, U)) :
    (A.veroneseSectionsEquiv d U hd x : ⨁ n, Γ(A.X n, U)) = A.veroneseSectionsAlgHom d U x := by
  simp [veroneseSectionsEquiv, AlgEquiv.ofInjective_apply]

/-- The degree-`k` component of the inverse Veronese sections equivalence is obtained by
transporting the degree-`d k` component back along `veronese_X`. -/
@[simp]
lemma veroneseSectionsEquiv_symm_apply (hd : d ≠ 0)
    (y : TauCeti.GradedAlgebra.veronese (A.gradedSectionsGrading U) d) (k : ℕ) :
    (A.veroneseSectionsEquiv d U hd).symm y k =
      (eqToHom (A.veronese_X d k).symm).app U (y.val (d * k)) := by
  have hmap : A.veroneseSectionsAlgHom d U ((A.veroneseSectionsEquiv d U hd).symm y) =
      y.val := by
    rw [← coe_veroneseSectionsEquiv A d U hd, AlgEquiv.apply_symm_apply]
  rw [← hmap, veroneseSectionsAlgHom_apply_mul A d U hd,
    Scheme.Modules.eqToHom_app_eqToHom_symm_app]

/-- The isomorphism `veroneseSectionsEquiv` carries the degree-`k` summand of the graded sections
of the Veronese subalgebra into the degree-`k` part of the Veronese grading. -/
theorem veroneseSectionsEquiv_mem_veroneseGrading (hd : d ≠ 0)
    {k : ℕ} {x : ⨁ k, Γ((A.veronese d).X k, U)}
    (hx : x ∈ (A.veronese d).gradedSectionsGrading U k) :
    A.veroneseSectionsEquiv d U hd x ∈
      TauCeti.GradedAlgebra.veroneseGrading (A.gradedSectionsGrading U) d k := by
  rw [TauCeti.GradedAlgebra.mem_veroneseGrading, coe_veroneseSectionsEquiv]
  exact A.veroneseSectionsAlgHom_mem_gradedSectionsGrading d U hx

/-- The isomorphism `veroneseSectionsEquiv` carries the degree-`k` summand of the graded sections
of the Veronese subalgebra onto the degree-`k` part of the Veronese grading. -/
theorem map_veroneseSectionsEquiv_gradedSectionsGrading
    (hd : d ≠ 0) (k : ℕ) :
    ((A.veronese d).gradedSectionsGrading U k).map
        (A.veroneseSectionsEquiv d U hd).toLinearEquiv.toLinearMap =
      TauCeti.GradedAlgebra.veroneseGrading (A.gradedSectionsGrading U) d k := by
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact A.veroneseSectionsEquiv_mem_veroneseGrading d U hd hx
  · have hx' := TauCeti.GradedAlgebra.mem_veroneseGrading.mp hx
    obtain ⟨y, hy⟩ := DirectSum.mem_summand.mp hx'
    refine ⟨DirectSum.of (fun k ↦ Γ((A.veronese d).X k, U)) k
      ((eqToHom (A.veronese_X d k).symm).app U y),
      (A.veronese d).of_mem_gradedSectionsGrading k _, Subtype.ext ?_⟩
    simp only [AlgEquiv.toLinearEquiv_toLinearMap, AlgEquiv.toLinearMap_apply]
    rw [coe_veroneseSectionsEquiv A d U hd, veroneseSectionsAlgHom_of_inv]
    exact hy

/-- The Veronese sections map with codomain restricted to the Veronese grading.
For nonzero `d`, it is the graded ring homomorphism underlying `veroneseSectionsEquiv`. -/
def veroneseSectionsGradedHom :
    (A.veronese d).gradedSectionsGrading U →+*ᵍ
      TauCeti.GradedAlgebra.veroneseGrading (A.gradedSectionsGrading U) d where
  __ := ((A.veroneseSectionsAlgHom d U).codRestrict _ fun x ↦
    (A.range_veroneseSectionsAlgHom d U) ▸
      (A.veroneseSectionsAlgHom d U).mem_range_self x).toRingHom
  map_mem {k x} hx := by
    apply TauCeti.GradedAlgebra.mem_veroneseGrading.mpr
    rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.coe_codRestrict]
    exact A.veroneseSectionsAlgHom_mem_gradedSectionsGrading d U hx

/-- The graded Veronese sections homomorphism acts in the ambient section ring by
`veroneseSectionsAlgHom`. -/
@[simp]
lemma coe_veroneseSectionsGradedHom_apply
    (x : ⨁ k, Γ((A.veronese d).X k, U)) :
    (A.veroneseSectionsGradedHom d U x : ⨁ n, Γ(A.X n, U)) =
      A.veroneseSectionsAlgHom d U x := by
  rfl

section

variable [NeZero d]

/-- The inverse of the Veronese sections equivalence as a degree-preserving ring homomorphism. -/
def veroneseSectionsGradedInv :
    TauCeti.GradedAlgebra.veroneseGrading (A.gradedSectionsGrading U) d →+*ᵍ
      (A.veronese d).gradedSectionsGrading U where
  __ := (A.veroneseSectionsEquiv d U (NeZero.ne d)).symm.toRingHom
  map_mem {k x} hx := by
    obtain ⟨y, hy, hxy⟩ := Submodule.mem_map.mp
      ((A.map_veroneseSectionsEquiv_gradedSectionsGrading d U (NeZero.ne d) k).symm ▸ hx)
    have h : A.veroneseSectionsEquiv d U (NeZero.ne d) y = x := hxy
    rw [← h]
    exact ((A.veroneseSectionsEquiv d U (NeZero.ne d)).symm_apply_apply y).symm ▸ hy

/-- The graded inverse acts by the inverse Veronese sections equivalence. -/
@[simp]
lemma coe_veroneseSectionsGradedInv_apply
    (x : TauCeti.GradedAlgebra.veronese (A.gradedSectionsGrading U) d) :
    A.veroneseSectionsGradedInv d U x =
      (A.veroneseSectionsEquiv d U (NeZero.ne d)).symm x :=
  (rfl)

/-- The graded inverse is a right inverse to the graded Veronese sections homomorphism. -/
theorem veroneseSectionsGraded_rightInverse :
    Function.RightInverse (A.veroneseSectionsGradedInv d U)
      (A.veroneseSectionsGradedHom d U) := by
  intro x
  apply Subtype.ext
  rw [coe_veroneseSectionsGradedHom_apply, ← coe_veroneseSectionsEquiv A d U (NeZero.ne d)]
  exact congrArg Subtype.val ((A.veroneseSectionsEquiv d U (NeZero.ne d)).apply_symm_apply x)

/-- The graded inverse is a left inverse to the graded Veronese sections homomorphism. -/
theorem veroneseSectionsGraded_leftInverse :
    Function.LeftInverse (A.veroneseSectionsGradedInv d U)
      (A.veroneseSectionsGradedHom d U) := by
  intro x
  have h : A.veroneseSectionsGradedHom d U x =
      A.veroneseSectionsEquiv d U (NeZero.ne d) x := Subtype.ext (by simp)
  rw [h]
  exact (A.veroneseSectionsEquiv d U (NeZero.ne d)).symm_apply_apply x

end

variable {U} {V : X.Opens} (f : V ⟶ U)

/-- The homomorphism `veroneseSectionsAlgHom` commutes with restriction of sections. -/
theorem veroneseSectionsAlgHom_restrictGradedSections
    (x : ⨁ k, Γ((A.veronese d).X k, U)) :
    A.veroneseSectionsAlgHom d V ((A.veronese d).restrictGradedSections f x) =
      A.restrictGradedSections f (A.veroneseSectionsAlgHom d U x) := by
  refine DFunLike.congr_fun (DirectSum.ringHom_ext
    (f := (A.veroneseSectionsAlgHom d V).toRingHom.comp ((A.veronese d).restrictGradedSections f))
    (g := (A.restrictGradedSections f).comp (A.veroneseSectionsAlgHom d U).toRingHom)
    fun k y ↦ ?_) x
  calc A.veroneseSectionsAlgHom d V ((A.veronese d).restrictGradedSections f
        (DirectSum.of (fun k ↦ Γ((A.veronese d).X k, U)) k y))
      = DirectSum.of _ (d * k) ((eqToHom (A.veronese_X d k)).app V
          (((A.veronese d).X k).presheaf.map f.op y)) :=
        (congrArg _ ((A.veronese d).restrictGradedSections_of f k y)).trans
          (veroneseSectionsAlgHom_of A d V k _)
    _ = DirectSum.of _ (d * k) ((A.X (d * k)).presheaf.map f.op
          ((eqToHom (A.veronese_X d k)).app U y)) :=
        congrArg _ (PresheafOfModules.naturality_apply (eqToHom (A.veronese_X d k)).val f.op y)
    _ = A.restrictGradedSections f (A.veroneseSectionsAlgHom d U
          (DirectSum.of (fun k ↦ Γ((A.veronese d).X k, U)) k y)) :=
        ((congrArg _ (veroneseSectionsAlgHom_of A d U k y)).trans
          (A.restrictGradedSections_of f (d * k) _)).symm

/-- The degree-preserving Veronese sections homomorphisms commute with restriction. -/
theorem veroneseSectionsGradedHom_comp_restrictGradedSectionsGradedHom :
    (A.veroneseSectionsGradedHom d V).comp
        ((A.veronese d).restrictGradedSectionsGradedHom f) =
      (TauCeti.GradedAlgebra.veroneseMap d (A.restrictGradedSectionsGradedHom f)).comp
        (A.veroneseSectionsGradedHom d U) := by
  apply GradedRingHom.ext
  intro x
  apply Subtype.ext
  simp only [GradedRingHom.comp_apply, coe_veroneseSectionsGradedHom_apply,
    TauCeti.GradedAlgebra.coe_veroneseMap_apply, restrictGradedSectionsGradedHom_apply]
  exact A.veroneseSectionsAlgHom_restrictGradedSections d f x

end CategoryTheory.CommMon

end
