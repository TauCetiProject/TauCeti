/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.DeRham
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Mul
import all TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Basic

/-!
# Wedge products of relative algebraic differential forms

For a scheme over a commutative ring, the wedge product of relative forms is induced by
exterior multiplication of the sheaves of forms. The comparison with algebraic differential
forms over affine opens identifies their wedge products. In particular, the sheaf de Rham
differential satisfies the signed Leibniz rule on every open. In particular, it is linear over
functions whose own differential is zero (`differentialFormsDApp_smul_of_d_eq_zero`), and over
`m`-th powers whenever `m = 0` on the open (`differentialFormsDApp_pow_smul_of_natCast_eq_zero`,
specializing to `p`-th powers in characteristic `p`).

See [the Stacks Project, Tag 0FKF](https://stacks.math.columbia.edu/tag/0FKF) for the affine
exterior differential.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite TopologicalSpace

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]

local notation "Ωᶠ" => differentialForms R (X ↘ Spec (CommRingCat.of R))

/-- Wedge product of the sheaves of relative forms, induced by sheaf exterior multiplication. -/
def differentialFormsWedge (i j : ℕ) : Ωᶠ i ⊗ Ωᶠ j ⟶ Ωᶠ (i + j) :=
  SheafOfModules.exteriorPowerMul (R := X.sheaf) (X.relativeDifferentials R) i j

/-- The wedge of relative forms is sheaf exterior multiplication under the identifications
of the form sheaves with exterior powers of the relative differentials. -/
theorem differentialFormsWedge_def (i j : ℕ) :
    differentialFormsWedge R X i j =
      (eqToHom (differentialForms_def R X i) ⊗ₘ eqToHom (differentialForms_def R X j)) ≫
        SheafOfModules.exteriorPowerMul (R := X.sheaf) (X.relativeDifferentials R) i j ≫
        eqToHom (differentialForms_def R X (i + j)).symm := by
  -- Each transport is an identity because the corresponding sheaves agree definitionally.
  have h (n : ℕ) : eqToHom (differentialForms_def R X n) = 𝟙 (Ωᶠ n) := rfl
  have h' : eqToHom (differentialForms_def R X (i + j)).symm = 𝟙 (Ωᶠ (i + j)) := rfl
  erw [h, h', tensorHom_id, id_whiskerRight, Category.id_comp, Category.comp_id]
  rfl

-- The sheaf laws below use the definitional identifications of `differentialForms`,
-- `differentialFormsWedge` and `differentialFormsZeroIso` with the exterior power,
-- `exteriorPowerMul` and the component of `exteriorPowerZeroIso`, respectively.
-- The identifications from `Forms.Basic` use `import all` above.

/-- The sheaf wedge product is associative, with the canonical transport of degrees. -/
@[reassoc]
theorem differentialFormsWedge_assoc (i j k : ℕ) :
    (differentialFormsWedge R X i j ▷ Ωᶠ k) ≫ differentialFormsWedge R X (i + j) k =
      (α_ (Ωᶠ i) (Ωᶠ j) (Ωᶠ k)).hom ≫ (Ωᶠ i ◁ differentialFormsWedge R X j k) ≫
        differentialFormsWedge R X i (j + k) ≫
          eqToHom (congrArg (fun n ↦ Ωᶠ n) (Nat.add_assoc i j k).symm) :=
  SheafOfModules.exteriorPowerMul_assoc (R := X.sheaf) (X.relativeDifferentials R) i j k

/-- Transposing the factors of the sheaf wedge introduces the Koszul sign. -/
@[reassoc]
theorem differentialFormsWedge_comm (i j : ℕ) :
    (β_ (Ωᶠ i) (Ωᶠ j)).hom ≫ differentialFormsWedge R X j i =
      (-1 : ℤ) ^ (i * j) •
        (differentialFormsWedge R X i j ≫ eqToHom (congrArg (fun n ↦ Ωᶠ n) (Nat.add_comm i j))) :=
  SheafOfModules.exteriorPowerMul_comm (R := X.sheaf) (X.relativeDifferentials R) i j

/-- The zeroth form sheaf is the left unit for the wedge product. -/
@[reassoc]
theorem differentialFormsWedge_one_mul (i : ℕ) :
    ((differentialFormsZeroIso R (X ↘ Spec (.of R))).inv ▷ Ωᶠ i) ≫
      differentialFormsWedge R X 0 i =
    (λ_ (Ωᶠ i)).hom ≫ eqToHom (congrArg (fun n ↦ Ωᶠ n) (Nat.zero_add i).symm) :=
  SheafOfModules.exteriorPowerMul_one_mul (R := X.sheaf) (X.relativeDifferentials R) i

/-- The zeroth form sheaf is the right unit for the wedge product. -/
@[reassoc]
theorem differentialFormsWedge_mul_one (i : ℕ) :
    (Ωᶠ i ◁ (differentialFormsZeroIso R (X ↘ Spec (.of R))).inv) ≫
      differentialFormsWedge R X i 0 = (ρ_ (Ωᶠ i)).hom := by
  refine (SheafOfModules.exteriorPowerMul_mul_one (R := X.sheaf)
    (X.relativeDifferentials R) i).trans ?_
  -- The degree transport is an identity because `i + 0` reduces to `i`.
  rw [eqToHom_refl, Category.comp_id]
  rfl

/-- Wedge product of sections of relative forms over the same open. -/
def differentialFormsWedgeApp {i j : ℕ} (U : X.Opens) :
    Γ(Ωᶠ i, U) →ₗ[Γ(X, U)] Γ(Ωᶠ j, U) →ₗ[Γ(X, U)] Γ(Ωᶠ (i + j), U) :=
  TensorProduct.curry (((Scheme.Modules.sectionsFunctor U).map
    (differentialFormsWedge R X i j)).hom ∘ₗ
      (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) (Ωᶠ i) (Ωᶠ j)).hom)

/-- The sectionwise wedge is evaluation of the sheaf wedge on a pure tensor. -/
theorem differentialFormsWedgeApp_apply {i j : ℕ} (U : X.Opens)
    (α : Γ(Ωᶠ i, U)) (β : Γ(Ωᶠ j, U)) :
    differentialFormsWedgeApp R X U α β =
      (differentialFormsWedge R X i j).app U (Scheme.Modules.tmulRight (Ωᶠ i) β α) := by
  rw [Scheme.Modules.tmulRight_apply]
  -- The sections functor evaluates a sheaf morphism by `Scheme.Modules.Hom.app`.
  rfl

/-- Sectionwise wedges are associative, with transport along associativity of degrees. -/
theorem differentialFormsWedgeApp_assoc {i j k : ℕ} (U : X.Opens)
    (a : Γ(Ωᶠ i, U)) (b : Γ(Ωᶠ j, U)) (c : Γ(Ωᶠ k, U)) :
    differentialFormsWedgeApp R X U (differentialFormsWedgeApp R X U a b) c =
      (eqToHom (congrArg (fun n ↦ Ωᶠ n) (Nat.add_assoc i j k).symm)).app U
        (differentialFormsWedgeApp R X U a (differentialFormsWedgeApp R X U b c)) := by
  open Scheme.Modules in
  simpa only [Hom.comp_app, ConcreteCategory.comp_apply, whiskerRight_app_tmulRight,
    associator_hom_app_tmulRight, whiskerLeft_app_tmulRight, differentialFormsWedgeApp_apply]
    using congrArg (fun f ↦ Hom.app f U (tmulRight (Ωᶠ i ⊗ Ωᶠ j) c (tmulRight (Ωᶠ i) b a)))
      (differentialFormsWedge_assoc R X i j k)

/-- Swapping sectionwise wedge factors introduces the Koszul sign and exchanges the degrees. -/
theorem differentialFormsWedgeApp_comm {i j : ℕ} (U : X.Opens)
    (a : Γ(Ωᶠ i, U)) (b : Γ(Ωᶠ j, U)) :
    differentialFormsWedgeApp R X U b a =
      (-1 : ℤ) ^ (i * j) •
        (eqToHom (congrArg (fun n ↦ Ωᶠ n) (Nat.add_comm i j))).app U
          (differentialFormsWedgeApp R X U a b) := by
  open Scheme.Modules in
  have hz (r : ℤ) (f : Ωᶠ i ⊗ Ωᶠ j ⟶ Ωᶠ (j + i)) :
      (r • f).app U (tmulRight (Ωᶠ i) b a) = r • f.app U (tmulRight (Ωᶠ i) b a) := by
    rw [← sectionsFunctor_map_hom_apply, ← sectionsFunctor_map_hom_apply,
      Functor.map_zsmul, ModuleCat.hom_zsmul]
    -- Integer scalar multiplication of the underlying linear map is pointwise.
    rfl
  open Scheme.Modules in
  simpa only [Hom.comp_app, ConcreteCategory.comp_apply, braiding_hom_app_tmulRight,
    hz, differentialFormsWedgeApp_apply]
    using congrArg (fun f ↦ Hom.app f U (tmulRight (Ωᶠ i) b a))
      (differentialFormsWedge_comm R X i j)

/-- Wedging a function on the left acts by scalar multiplication, with degree transport. -/
theorem differentialFormsWedgeApp_differentialFormsZeroIso_inv_left {i : ℕ} (U : X.Opens)
    (f : Γ(X, U)) (a : Γ(Ωᶠ i, U)) :
    differentialFormsWedgeApp R X U
      ((differentialFormsZeroIso R (X ↘ Spec (.of R))).inv.app U f) a =
      (eqToHom (congrArg (fun n ↦ Ωᶠ n) (Nat.zero_add i).symm)).app U (f • a) := by
  let g : 𝟙_ X.Modules ⟶ Ωᶠ 0 := (differentialFormsZeroIso R (X ↘ Spec (.of R))).inv
  open Scheme.Modules in
  have h := congrArg (fun k ↦ Hom.app k U (tmulRight (𝟙_ X.Modules) a f))
    (differentialFormsWedge_one_mul R X i)
  -- The source of the degree-zero comparison is the tensor unit `𝒪_X`.
  change ((g ▷ Ωᶠ i) ≫ differentialFormsWedge R X 0 i).app U
    (Scheme.Modules.tmulRight (𝟙_ X.Modules) a f) = _ at h
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h
  open Scheme.Modules in
  erw [whiskerRight_app_tmulRight (𝟙_ X.Modules) (L := Ωᶠ i) g a f,
    leftUnitor_hom_app_tmulRight f a] at h
  rw [differentialFormsWedgeApp_apply]
  exact h

/-- Wedging a function on the right acts by scalar multiplication. -/
theorem differentialFormsWedgeApp_differentialFormsZeroIso_inv_right {i : ℕ} (U : X.Opens)
    (f : Γ(X, U)) (a : Γ(Ωᶠ i, U)) :
    differentialFormsWedgeApp R X U a
      ((differentialFormsZeroIso R (X ↘ Spec (.of R))).inv.app U f) =
      f • a := by
  let g : 𝟙_ X.Modules ⟶ Ωᶠ 0 := (differentialFormsZeroIso R (X ↘ Spec (.of R))).inv
  open Scheme.Modules in
  have h := congrArg (fun k ↦ Hom.app k U (tmulRight (Ωᶠ i) (L := 𝟙_ X.Modules) f a))
    (differentialFormsWedge_mul_one R X i)
  -- The source of the degree-zero comparison is the tensor unit `𝒪_X`.
  change ((Ωᶠ i ◁ g) ≫ differentialFormsWedge R X i 0).app U
    (Scheme.Modules.tmulRight (Ωᶠ i) (L := 𝟙_ X.Modules) f a) = _ at h
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h
  open Scheme.Modules in
  erw [whiskerLeft_app_tmulRight (Ωᶠ i) g f a, rightUnitor_hom_app_tmulRight (Ωᶠ i) f a] at h
  rw [differentialFormsWedgeApp_apply]
  exact h

/-- Restricting a wedge product restricts both factors. -/
@[simp]
theorem map_differentialFormsWedgeApp {i j : ℕ} {U V : X.Opens} (h : V ≤ U)
    (α : Γ(Ωᶠ i, U)) (β : Γ(Ωᶠ j, U)) :
    (Ωᶠ (i + j)).presheaf.map (homOfLE h).op (differentialFormsWedgeApp R X U α β) =
      differentialFormsWedgeApp R X V
        ((Ωᶠ i).presheaf.map (homOfLE h).op α) ((Ωᶠ j).presheaf.map (homOfLE h).op β) := by
  rw [differentialFormsWedgeApp_apply, differentialFormsWedgeApp_apply,
    ← Scheme.Modules.Hom.naturality_apply, Scheme.Modules.map_tmulRight]

/-- Over an affine open, the comparison with ring-theoretic forms preserves wedges. -/
@[simp]
theorem differentialFormsWedgeApp_differentialFormsSectionsEquiv (U : X.affineOpens)
    {i j : ℕ} (α : letI : Algebra R Γ(X, U) := X.algebraOfOver R U.val
      DeRham.Forms R Γ(X, U) i) (β : letI : Algebra R Γ(X, U) := X.algebraOfOver R U.val
      DeRham.Forms R Γ(X, U) j) :
    letI : Algebra R Γ(X, U) := X.algebraOfOver R U.val
    differentialFormsWedgeApp R X U.val (differentialFormsSectionsEquiv R X U i α)
        (differentialFormsSectionsEquiv R X U j β) =
      differentialFormsSectionsEquiv R X U (i + j)
        (exteriorPower.wedge Γ(X, U) (KaehlerDifferential R Γ(X, U)) i j α β) := by
  let : Algebra R Γ(X, U) := X.algebraOfOver R U.val
  let e := relativeDifferentialsSectionsEquiv R X U
  have he (n : ℕ) (ω : DeRham.Forms R Γ(X, U) n) :
      differentialFormsSectionsEquiv R X U n ω =
        (X.relativeDifferentials R).exteriorPowerSections U.val n
          (exteriorPower.map n e.toLinearMap ω) := by
    rw [← LinearEquiv.exteriorPower_toLinearMap]
    -- The comparison's transport is definitionally the identity on the form sheaf.
    exact differentialFormsSectionsEquiv_apply R X U n ω
  -- The comparison uses `Γ(X, U)` while the sectionwise wedge is evaluated on `U.val`.
  erw [differentialFormsWedgeApp_apply, he, he, he]
  unfold differentialFormsWedge
  -- The form sheaves identify definitionally with the exterior powers in the multiplication law.
  erw [Scheme.Modules.exteriorPowerMul_app_tmulRight]
  exact congrArg ((X.relativeDifferentials R).exteriorPowerSections U.val (i + j))
    (exteriorPower.wedge_map_apply e.toLinearMap α β)

/-- An odd-degree form wedges with itself to zero over every open, in any characteristic. -/
theorem differentialFormsWedgeApp_self_eq_zero_of_odd {i : ℕ} (hi : Odd i)
    (U : X.Opens) (α : Γ(Ωᶠ i, U)) : differentialFormsWedgeApp R X U α α = 0 := by
  rw [differentialFormsWedgeApp_apply]
  -- The form sheaves and their wedge are definitionally the exterior powers and their product.
  exact (X.relativeDifferentials R).exteriorPowerMul_app_self_eq_zero_of_odd U hi α

/-- The relative de Rham differential satisfies the graded Leibniz rule on any open. The
first term is transported from degree `(i + 1) + j` to degree `(i + j) + 1`. -/
theorem differentialFormsDApp_wedge {i j : ℕ} (U : X.Opens)
    (α : Γ(Ωᶠ i, U)) (β : Γ(Ωᶠ j, U)) :
    differentialFormsDApp R X (i + j) U (differentialFormsWedgeApp R X U α β) =
      (eqToHom (congrArg (fun n ↦ Ωᶠ n) (Nat.succ_add i j))).app U
        (differentialFormsWedgeApp R X U (differentialFormsDApp R X i U α) β) +
      (-1 : ℤ) ^ i • differentialFormsWedgeApp R X U α (differentialFormsDApp R X j U β) := by
  refine Scheme.Modules.sections_ext_of_isAffineOpen fun V hV hVU ↦ ?_
  simp only [map_differentialFormsDApp R X _ hVU, map_differentialFormsWedgeApp,
    map_add, map_zsmul, ← Scheme.Modules.Hom.naturality_apply]
  -- The second wedge has degree `i + (j + 1)`, definitionally `i + j + 1`.
  erw [map_differentialFormsWedgeApp R X (i := i) (j := j + 1) hVU,
    map_differentialFormsDApp R X j hVU]
  let W : X.affineOpens := ⟨V, hV⟩
  let : Algebra R Γ(X, W) := X.algebraOfOver R W.val
  obtain ⟨a, ha⟩ := (differentialFormsSectionsEquiv R X W i).surjective
    ((Ωᶠ i).presheaf.map (homOfLE hVU).op α)
  obtain ⟨b, hb⟩ := (differentialFormsSectionsEquiv R X W j).surjective
    ((Ωᶠ j).presheaf.map (homOfLE hVU).op β)
  rw [← ha, ← hb]
  -- The affine formulas evaluate over `W.val`, the underlying open `V`.
  erw [differentialFormsWedgeApp_differentialFormsSectionsEquiv R X W,
    differentialFormsDApp_differentialFormsSectionsEquiv R X W,
    differentialFormsDApp_differentialFormsSectionsEquiv R X W,
    differentialFormsDApp_differentialFormsSectionsEquiv R X W,
    differentialFormsWedgeApp_differentialFormsSectionsEquiv R X W,
    differentialFormsWedgeApp_differentialFormsSectionsEquiv R X W]
  rw [DeRham.d_wedge, map_add, map_zsmul,
    differentialFormsSectionsEquiv_cast R X W (Nat.succ_add i j)]
  -- `i + (j + 1)` and `(i + j) + 1` give the same degree by the definition of addition.
  rfl

/-- The de Rham differential commutes with multiplication by a function whose differential is
zero. -/
theorem differentialFormsDApp_smul_of_d_eq_zero (n : ℕ) (U : X.Opens) {a : Γ(X, U)}
    (ha : (X.universalDerivation R).d (X := op U) a = 0) (ω : Γ(Ωᶠ n, U)) :
    differentialFormsDApp R X n U (a • ω) = a • differentialFormsDApp R X n U ω := by
  have hz : differentialFormsDApp R X 0 U
      ((differentialFormsZeroIso R (X ↘ Spec (.of R))).inv.app U a) = 0 :=
    (differentialFormsOneIso R X).hom.app_injective_of_mono U
      ((differentialFormsDApp_zero_eq_universalDerivation_d R X U a).trans
        (ha.trans (map_zero _).symm))
  have h : differentialFormsDApp R X n U (differentialFormsWedgeApp R X U ω
      ((differentialFormsZeroIso R (X ↘ Spec (.of R))).inv.app U a)) =
      differentialFormsWedgeApp R X U (differentialFormsDApp R X n U ω)
        ((differentialFormsZeroIso R (X ↘ Spec (.of R))).inv.app U a) := by
    refine (differentialFormsDApp_wedge R X (j := 0) U ω _).trans ?_
    rw [hz, map_zero, smul_zero]
    -- The transport is along `n + 1 + 0 = n + 0 + 1`, which holds by definition.
    exact add_zero _
  exact (congrArg (differentialFormsDApp R X n U)
    (differentialFormsWedgeApp_differentialFormsZeroIso_inv_right R X U a ω).symm).trans
      (h.trans (differentialFormsWedgeApp_differentialFormsZeroIso_inv_right R X U a _))

/-- If `m = 0` in `Γ(X, U)`, the sheaf de Rham differential commutes with multiplication by
`a ^ m` on `U` (in particular, with `p`-th powers in characteristic `p`). -/
theorem differentialFormsDApp_pow_smul_of_natCast_eq_zero (n : ℕ) (U : X.Opens) {m : ℕ}
    (hm : (m : Γ(X, U)) = 0) (a : Γ(X, U)) (ω : Γ(Ωᶠ n, U)) :
    differentialFormsDApp R X n U (a ^ m • ω) = a ^ m • differentialFormsDApp R X n U ω := by
  refine differentialFormsDApp_smul_of_d_eq_zero R X n U ?_ ω
  have hd_pow : ∀ k : ℕ, (X.universalDerivation R).d (X := op U) (a ^ k) =
      (k : Γ(X, U)) • a ^ (k - 1) • (X.universalDerivation R).d (X := op U) a := by
    intro k
    induction k with
    | zero => simp [(X.universalDerivation R).d_one]
    | succ k ih =>
      rw [pow_succ, (X.universalDerivation R).d_mul, ih]
      cases k with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel, smul_smul, ← add_smul]
        congr 1
        push_cast
        ring
  rw [hd_pow m, hm, zero_smul]

/-- In characteristic `p` over `R`, the sheaf de Rham differential commutes with multiplication by
`p`-th powers `a ^ p` on every open `U`. -/
theorem differentialFormsDApp_pow_char_smul (p : ℕ) [CharP R p] (n : ℕ) (U : X.Opens)
    (a : Γ(X, U)) (ω : Γ(Ωᶠ n, U)) :
    differentialFormsDApp R X n U (a ^ p • ω) = a ^ p • differentialFormsDApp R X n U ω :=
  differentialFormsDApp_pow_smul_of_natCast_eq_zero R X n U (by
    let _ : Algebra R Γ(X, U) := X.algebraOfOver R U
    rw [← map_natCast (algebraMap R Γ(X, U)), CharP.cast_eq_zero, map_zero]) a ω

end

end TauCeti.AlgebraicGeometry
