/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import TauCeti.AlgebraicGeometry.Sites.Fppf.SheafLift
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.RingTheory.Norm.Defs
import TauCeti.Algebra.MonoidAlgebra.FaithfullyFlat
import TauCeti.AlgebraicGeometry.Sites.Fppf.Field

/-!
# Example: the lift to fppf coefficients does not preserve epimorphisms

Let `D` be the sheaf of abelian groups `T ↦ Hom(ℚ, Γ(T, O_T)ˣ)` on the big fpqc site of a scheme
`S`: a section is a compatible system of roots of a unit. For `S = Spec k` it is the sheaf of points
of `Spec k[ℚ]`. Evaluation at `1 ∈ ℚ` is a morphism `D ⟶ 𝔾_m`, dual to the inclusion `ℤ ⊆ ℚ`.

* It is an epimorphism of fpqc sheaves over every scheme `S`. A unit on `T` is a morphism from `T`
  to `Spec ℤ[ℤ]`, and it acquires a compatible system of roots on the pullback of `Spec ℤ[ℚ]`, which
  is faithfully flat over `Spec ℤ[ℤ]`.
* Its lift to fppf coefficients (`AlgebraicGeometry.Scheme.fppfSheafLift`) is not an epimorphism
  over a field `k`. Otherwise the unit `t` on `Spec k(t)` would have a compatible system of roots in
  a finite extension `L` of `k(t)`. If `rⁿ = t` in `L`, the degree in `t` of the norm of `r` is
  `[L : k(t)] / n`, which is not an integer for `n = [L : k(t)] + 1`.

So the hypothesis of local surjectivity for the fppf topology in
`AlgebraicGeometry.Scheme.shortExact_map_fppfSheafLift` cannot be dropped.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry.FppfSheafLiftExamples

universe u

/-- The functor `G ↦ Hom(ℚ, G)` on abelian groups. -/
@[expose, simps]
noncomputable def ratHomFunctor : AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} where
  obj G := AddCommGrpCat.of (ℚ →+ G)
  map f := AddCommGrpCat.ofHom (AddMonoidHom.compHom f.hom)

/-- Homomorphisms from `ℚ`, as a functor to types, are corepresented by `ℚ`. -/
private noncomputable def ratHomFunctorForgetIso :
    ratHomFunctor.{u} ⋙ CategoryTheory.forget AddCommGrpCat ≅
      coyoneda.obj (op (AddCommGrpCat.of (ULift.{u} ℚ))) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun f := AddCommGrpCat.ofHom (f.comp AddEquiv.ulift.toAddMonoidHom)
      invFun f := f.hom.comp AddEquiv.ulift.symm.toAddMonoidHom
      left_inv _ := rfl
      right_inv _ := rfl }) fun _ ↦ rfl

variable (S : Scheme.{u})

/-- The sheaf `T ↦ Hom(ℚ, Γ(T, O_T)ˣ)` of compatible systems of roots of units, on the big fpqc site
of `S`. -/
@[expose]
noncomputable def ratGm : Sheaf (fpqcTopology.over S) AddCommGrpCat.{u} where
  obj := (Gm S).obj ⋙ ratHomFunctor
  property := by
    -- a presheaf of abelian groups is a sheaf when homomorphisms from every group, here `ℚ`, into
    -- it form a sheaf of types
    refine Presheaf.isSheaf_of_isSheaf_comp _ _ (CategoryTheory.forget AddCommGrpCat.{u}) ?_
    rw [isSheaf_iff_isSheaf_of_type]
    exact Presieve.isSheaf_iso _
      (Functor.isoWhiskerLeft (Gm S).obj ratHomFunctorForgetIso.{u}).symm
      ((Gm S).property (AddCommGrpCat.of (ULift.{u} ℚ)))

/-- The sections of `ratGm` over `T` are the homomorphisms from `ℚ` to `𝔾_m(T)`. -/
noncomputable def ratGmObjEquiv (T : Over S) :
    (ratGm S).obj.obj (op T) ≃+ (ℚ →+ (Gm S).obj.obj (op T)) :=
  AddEquiv.refl _

/-- Evaluation at `1`, the morphism `Hom(ℚ, 𝔾_m) ⟶ 𝔾_m` dual to the inclusion `ℤ ⊆ ℚ`. -/
noncomputable def ratGmEval : ratGm S ⟶ Gm S where
  hom :=
    { app _ := AddCommGrpCat.ofHom (AddMonoidHom.eval (1 : ℚ))
      naturality _ _ _ := rfl }

lemma ratGmEval_app_apply (T : Over S) (r : (ratGm S).obj.obj (op T)) :
    (ratGmEval S).hom.app (op T) r = ratGmObjEquiv S T r 1 :=
  (rfl)

section Represent

variable (k A : Type u) [CommRing k] [CommRing A] [Algebra k A]

/-- The spectrum of a `k`-algebra, as a scheme over `Spec k`. -/
noncomputable abbrev specOver : Over (Spec (.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))

/-- **`Hom(ℚ, 𝔾_m)` is represented by `Spec k[ℚ]`** on affine schemes: for a `k`-algebra `A`, its
sections over `Spec A` are the `k`-algebra homomorphisms `k[ℚ] ⟶ A`. -/
noncomputable def ratGmObjSpecEquiv :
    (ratGm (Spec (.of k))).obj.obj (op (specOver k A)) ≃
      (MonoidAlgebra k (Multiplicative ℚ) →ₐ[k] A) :=
  let e : (ratGm (Spec (.of k))).obj.obj (op (specOver k A)) ≃+ (ℚ →+ Additive Aˣ) :=
    (ratGmObjEquiv _ (specOver k A)).trans
      (gmObjSpecEquiv (Spec (.of k)) (.of A) (specOver k A).hom).addMonoidHomCongrRight
  let e' : (Multiplicative ℚ →* Aˣ) ≃ (Multiplicative ℚ →* A) :=
    { toFun f := (Units.coeHom A).comp f
      invFun f := f.toHomUnits
      left_inv _ := by ext; rfl
      right_inv _ := by ext; rfl }
  (e.toEquiv.trans AddMonoidHom.toMultiplicativeLeft).trans
    (e'.trans (MonoidAlgebra.lift k A (Multiplicative ℚ)))

variable {k A}

/-- The homomorphism `k[ℚ] ⟶ A` of a section `r` sends the basis element of `q` to `r(q)`. -/
lemma ratGmObjSpecEquiv_apply_of (r : (ratGm (Spec (.of k))).obj.obj (op (specOver k A))) (q : ℚ) :
    ratGmObjSpecEquiv k A r (MonoidAlgebra.of k _ (Multiplicative.ofAdd q)) =
      ((gmObjSpecEquiv (Spec (.of k)) (.of A) (specOver k A).hom
        (ratGmObjEquiv _ (specOver k A) r q)).toMul : A) :=
  MonoidAlgebra.lift_of (R := k) (A := A) (M := Multiplicative ℚ) _ _

/-- Evaluation at `1` is composition with `k[ℤ] ⟶ k[ℚ]`: the unit it gives is the image of the
coordinate of `k[ℤ]`, the basis element of `1`. -/
lemma coe_gmObjSpecEquiv_ratGmEval (r : (ratGm (Spec (.of k))).obj.obj (op (specOver k A))) :
    ((gmObjSpecEquiv (Spec (.of k)) (.of A) (specOver k A).hom
        ((ratGmEval _).hom.app (op (specOver k A)) r)).toMul : A) =
      ratGmObjSpecEquiv k A r (MonoidAlgebra.of k _ (Multiplicative.ofAdd 1)) := by
  rw [ratGmEval_app_apply, ratGmObjSpecEquiv_apply_of]

end Represent

/-- A compatible system of roots of the unit `s` after pullback along `f` puts `f` in the image
sieve of evaluation at `s`. -/
private lemma imageSieve_ratGmEval {T T' : Over S} (f : T' ⟶ T) (s : Γ(T.left, ⊤)ˣ)
    (r : ℚ →+ Additive Γ(T'.left, ⊤)ˣ)
    (hr : (r 1).toMul = Units.map f.left.appTop.hom.toMonoidHom s) :
    Presheaf.imageSieve (ratGmEval S).hom (F := (ratGm S).obj) (G := (Gm S).obj)
      (Additive.ofMul s) f :=
  ⟨r, (congrArg Additive.ofMul hr).trans (Gm_map_apply S f (Additive.ofMul s)).symm⟩

section Fpqc

/-- The integers in the universe `u`. -/
private abbrev Z : Type u := ULift.{u} ℤ

/-- The inclusion `ℤ ⊆ ℚ` of character groups. -/
private abbrev intToRat : Multiplicative ℤ →* Multiplicative ℚ :=
  AddMonoidHom.toMultiplicative (Int.castAddHom ℚ)

private lemma intToRat_injective : Function.Injective intToRat := fun _ _ h ↦
  Multiplicative.toAdd.injective (Int.cast_injective (α := ℚ) (congrArg Multiplicative.toAdd h))

/-- The ring homomorphism `ℤ[ℤ] ⟶ A` given by a unit of `A`. -/
private noncomputable def ofUnit {A : Type u} [CommRing A] (s : Aˣ) :
    MonoidAlgebra Z.{u} (Multiplicative ℤ) →+* A :=
  MonoidAlgebra.liftNCRingHom ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom)
    ((Units.coeHom A).comp (zpowersHom Aˣ s)) fun _ _ ↦ Commute.all _ _

private lemma ofUnit_of {A : Type u} [CommRing A] (s : Aˣ) :
    ofUnit s (MonoidAlgebra.of _ _ (Multiplicative.ofAdd 1)) = s := by
  simp [ofUnit]

/-- **Units acquire compatible systems of roots fpqc locally.** -/
theorem exists_flat_surjective_ratHom {X : Scheme.{u}} (s : Γ(X, ⊤)ˣ) :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ X) (_ : Flat f) (_ : Surjective f) (_ : QuasiCompact f)
      (r : ℚ →+ Additive Γ(Y, ⊤)ˣ), (r 1).toMul = Units.map f.appTop.hom.toMonoidHom s := by
  let A := CommRingCat.of (MonoidAlgebra Z.{u} (Multiplicative ℤ))
  let B := CommRingCat.of (MonoidAlgebra Z.{u} (Multiplicative ℚ))
  let π : A ⟶ B := CommRingCat.ofHom (MonoidAlgebra.mapDomainRingHom Z intToRat)
  have hπ : Flat (Spec.map π) ∧ Surjective (Spec.map π) :=
    (flat_and_surjective_SpecMap_iff _).2
      (MonoidAlgebra.faithfullyFlat_mapDomainRingHom_of_injective Z intToRat
        intToRat_injective)
  have := hπ.1
  have := hπ.2
  let g : X ⟶ Spec A := X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (ofUnit s))
  let ψ : B ⟶ Γ(pullback g (Spec.map π), ⊤) :=
    (ΓSpecIso B).inv ≫ (pullback.snd g (Spec.map π)).appTop
  refine ⟨pullback g (Spec.map π), pullback.fst _ _, inferInstance, inferInstance, inferInstance,
    MonoidHom.toAdditiveRight ((Units.map ψ.hom.toMonoidHom).comp
      (MonoidAlgebra.of Z.{u} (Multiplicative ℚ)).toHomUnits), Units.ext ?_⟩
  have key : π ≫ ψ = CommRingCat.ofHom (ofUnit s) ≫ (pullback.fst g (Spec.map π)).appTop := by
    have h := congrArg Hom.appTop (pullback.condition (f := g) (g := Spec.map π))
    rw [Hom.comp_appTop, Hom.comp_appTop, Hom.comp_appTop, toSpecΓ_appTop] at h
    rw [ΓSpecIso_inv_naturality_assoc, ← h, Category.assoc, ← ΓSpecIso_inv_naturality_assoc,
      Iso.inv_hom_id_assoc]
  -- the generator of `ℤ[ℤ]` goes to `1 ∈ ℚ` in `ℤ[ℚ]`, and to `s` in the functions on `X`
  let x : MonoidAlgebra Z.{u} (Multiplicative ℤ) := MonoidAlgebra.of _ _ (Multiplicative.ofAdd 1)
  have hx : MonoidAlgebra.mapDomainRingHom Z.{u} intToRat x =
      MonoidAlgebra.of _ _ (Multiplicative.ofAdd (1 : ℚ)) := by
    simp [x]
  have h : ψ.hom (MonoidAlgebra.mapDomainRingHom Z.{u} intToRat x) =
      (pullback.fst g (Spec.map π)).appTop.hom (ofUnit s x) := congr($key x)
  rw [hx, ofUnit_of] at h
  exact h

/-- **`Hom(ℚ, 𝔾_m) ⟶ 𝔾_m` is an epimorphism of fpqc sheaves**, over every scheme. -/
instance epi_ratGmEval : Epi (ratGmEval S) := by
  have : Sheaf.IsLocallySurjective (ratGmEval S) := ⟨fun {T} s ↦ by
    obtain ⟨Y, f, _, _, _, r, hr⟩ := exists_flat_surjective_ratHom (X := T.left) s.toMul
    refine (GrothendieckTopology.mem_over_iff _ _).2 (fpqcTopology.superset_covering ?_
      (Precoverage.generate_mem_toGrothendieck f.singleton_mem_fpqcPrecoverage))
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨⟩
    rw [Sieve.overEquiv_iff]
    exact imageSieve_ratGmEval S _ _ r hr⟩
  infer_instance

end Fpqc

section Fppf

open RatFunc

variable (k : Type u) [Field k]

/-- In a finite extension `L` of `k(t)`, the element `t` has no root of order `[L : k(t)] + 1`. -/
lemma pow_finrank_add_one_ne (L : Type*) [Field L] [Algebra (RatFunc k) L]
    [FiniteDimensional (RatFunc k) L] (r : L) :
    r ^ (Module.finrank (RatFunc k) L + 1) ≠ algebraMap (RatFunc k) L RatFunc.X := by
  intro h
  set d := Module.finrank (RatFunc k) L
  have hd : 0 < d := Module.finrank_pos
  have hN := congrArg (Algebra.norm (RatFunc k)) h
  rw [map_pow, Algebra.norm_algebraMap] at hN
  have hdeg (x : RatFunc k) (hx : x ≠ 0) (n : ℕ) : (x ^ n).intDegree = n * x.intDegree := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, intDegree_mul (pow_ne_zero n hx) hx, ih]; push_cast; ring
  have hr : Algebra.norm (RatFunc k) r ≠ 0 := by
    intro h0
    rw [h0, zero_pow d.succ_ne_zero] at hN
    exact pow_ne_zero d RatFunc.X_ne_zero hN.symm
  have h1 := congrArg intDegree hN
  rw [hdeg _ hr, hdeg _ RatFunc.X_ne_zero, intDegree_X, mul_one] at h1
  have h2 : ((d + 1 : ℕ) : ℤ) ∣ (d : ℤ) := ⟨_, h1.symm⟩
  have := Nat.le_of_dvd hd (Int.natCast_dvd_natCast.1 h2)
  omega

/-- **The fppf lift of `Hom(ℚ, 𝔾_m) ⟶ 𝔾_m` is not an epimorphism** over a field. -/
theorem not_epi_map_ratGmEval :
    ¬ Epi ((fppfSheafLift (Spec (.of k))).map (ratGmEval (Spec (.of k)))) := by
  intro h
  let p : Spec (.of (RatFunc k)) ⟶ Spec (.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k (RatFunc k)))
  let t : (RatFunc k)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
  let s := (gmObjSpecEquiv (Spec (.of k)) (.of (RatFunc k)) p).symm (Additive.ofMul t)
  have hs := ((Sheaf.isLocallySurjective_iff_epi' _ _).2 h).imageSieve_mem (U := Over.mk p)
    (ULift.up s)
  obtain ⟨L, _, _, _, ⟨r⟩, hr⟩ := exists_finite_extension_of_mem_fppfTopology_over _ p hs
  replace hr : ratGmObjEquiv _ _ r 1 = (Gm (Spec (.of k))).obj.map (Over.homMk (Spec.map
    (CommRingCat.ofHom (algebraMap (RatFunc k) L))) : Over.mk (_ ≫ p) ⟶ Over.mk p).op s :=
    congrArg ULift.down hr
  let n := Module.finrank (RatFunc k) L + 1
  let e := gmObjSpecEquiv (Spec (.of k)) (.of L)
    (Spec.map (CommRingCat.ofHom (algebraMap (RatFunc k) L)) ≫ p)
  let r' : ℚ →+ Additive Lˣ := e.toAddMonoidHom.comp (ratGmObjEquiv _ _ r)
  have hr' : ((r' 1).toMul : L) = algebraMap (RatFunc k) L RatFunc.X := by
    refine (congrArg (fun x ↦ ((e x).toMul : L)) hr).trans
      ((coe_gmObjSpecEquiv_map_apply _ _ (CommRingCat.ofHom (algebraMap _ L)) rfl s).trans ?_)
    rw [AddEquiv.apply_symm_apply]
    rfl
  refine pow_finrank_add_one_ne k L (r' (1 / n)).toMul ?_
  rw [← hr', ← Units.val_pow_eq_pow_val, ← toMul_nsmul, ← map_nsmul]
  congr 4
  rw [nsmul_eq_mul, mul_one_div_cancel (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))]

/-- **`fppfSheafLift` does not preserve epimorphisms.** -/
theorem not_preservesEpimorphisms_fppfSheafLift :
    ¬ (fppfSheafLift (Spec (.of k))).PreservesEpimorphisms := fun _ ↦
  not_epi_map_ratGmEval k inferInstance

end Fppf

end TauCeti.AlgebraicGeometry.FppfSheafLiftExamples
