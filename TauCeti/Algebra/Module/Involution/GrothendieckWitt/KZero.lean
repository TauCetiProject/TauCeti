/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Involution.GrothendieckWitt.Basic
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.CategoryTheory.GrothendieckGroup.Split
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.StableEquivalent
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.Algebra.Module.Submodule.Finite

/-!
# The hyperbolic sequence of the symmetric Grothendieck–Witt group

Let `J` be an invertible module with involution on `M` over a ring `R`, and write
`D P = Hom_R(P, M)` for the coefficient dual of a left module. Duality induces an involution
`[P] ↦ [DP]` of the group `K₀(R)` of finitely generated projective left `R`-modules. The hyperbolic
form `H(P)` on `P ⊕ DP` gives a homomorphism from `K₀(R)` to the symmetric Grothendieck–Witt group
`GW₀(R; M)`, and since `H(DP)` is isometric to `H(P)`, it factors through the coinvariants of this
involution. This file proves that the sequence

`K₀(R)_{C₂} → GW₀(R; M) → W(R; M) → 0`

is exact, where `W(R; M)` is the symmetric Witt group. The point is that the quotient defining
`W(R; M)` is by all metabolic forms, which need not be hyperbolic; but a metabolic form has the same
class in `GW₀(R; M)` as a hyperbolic one.

In the other direction, sending a form to its underlying module gives a homomorphism from
`GW₀(R; M)` to the invariants of `K₀(R)`. Its composite with the hyperbolic map is the norm
`x ↦ x + D x`.

For example, let `R = ℤ` with the identity involution. The class of `ℤ` in `K₀(ℤ)` is sent to
`⟨1⟩ + ⟨-1⟩`, by `TauCeti.ModuleWithInvolution.SymmetricGrothendieckWittGroup.mk_add_mk_neg` for the
form `⟨1⟩`. This is also the class of the hyperbolic plane, although the form `⟨1⟩ ⊕ ⟨-1⟩` is odd
and the hyperbolic plane is even, so that they are not isometric.

The ring and the coefficient module live in the same universe, as they do in
`TauCeti.finiteProjectiveModules`.

## Main definitions

* `TauCeti.ModuleWithInvolution.IsInvertible.kZeroInvolution`: the involution `[P] ↦ [DP]`.
* `TauCeti.ModuleWithInvolution.SymmetricGrothendieckWittGroup.hyperbolicHom` and
  `TauCeti.ModuleWithInvolution.SymmetricGrothendieckWittGroup.hyperbolicCoinvariantsHom`: the
  hyperbolic map on `K₀(R)` and on its coinvariants.
* `TauCeti.ModuleWithInvolution.SymmetricGrothendieckWittGroup.forget`: the forgetful map.

## Main results

In the namespace `TauCeti.ModuleWithInvolution.SymmetricGrothendieckWittGroup`:

* `exact_hyperbolicHom_toSymmetricWittGroup` and
  `exact_hyperbolicCoinvariantsHom_toSymmetricWittGroup`: exactness at `GW₀(R; M)`.
* `kZeroInvolution_forget`: the class of the underlying module is invariant under duality.
* `forget_hyperbolicHom`: the composite of the hyperbolic and the forgetful map is the norm.

## References

* M. Knebusch, *Grothendieck- und Wittringe von nichtausgearteten symmetrischen Bilinearformen*,
  Sitzungsber. Heidelb. Akad. Wiss. Math.-Natur. Kl. 1969/70, 93–157.
* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus and
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of
  rings*, arXiv:2009.07225v4, Theorem 1.
-/

public section

noncomputable section

universe u

namespace TauCeti.ModuleWithInvolution

open CategoryTheory NonsingularSymmetricForm

variable {R : Type u} [Ring R] {M : Type u} [AddCommGroup M] [Module R M]
  {J : ModuleWithInvolution R M} (hJ : J.IsInvertible)

/-! ### The duality involution on `K₀` -/

namespace IsInvertible

/-- The coefficient dual `DP` of a finitely generated projective module `P`, as a finitely generated
projective module. -/
-- The body is exposed so that elements of the dual are functionals on `P`.
@[expose] def formDualObj (P : (finiteProjectiveModules R).FullSubcategory) :
    (finiteProjectiveModules R).FullSubcategory :=
  letI := hJ.finite
  letI := hJ.projective
  FiniteProjectiveModules.of R (J.FormDual P.obj)

/-- The underlying module of the dual object is the coefficient dual. -/
@[simp]
theorem formDualObj_obj (P : (finiteProjectiveModules R).FullSubcategory) :
    (hJ.formDualObj P).obj = .of R (J.FormDual P.obj) :=
  rfl

/-- The homomorphism `[P] ↦ [DP]` of `K₀(R)`. -/
private def kZeroDual : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory →+
    SplitK0.{u} (finiteProjectiveModules R).FullSubcategory :=
  SplitK0.lift
    { obj P := .of (hJ.formDualObj P)
      map_iso _ _ e := SplitK0.of_eq_of_linearEquiv <| .ofBijective _ <|
        J.formDualMap_bijective_of_bijective
          ((finiteProjectiveModules R).ι.mapIso e).symm.toLinearEquiv.bijective
      map_biprod P Q := SplitK0.of_eq_add_of_linearEquiv_prod <|
        (LinearEquiv.ofBijective _ (J.formDualMap_bijective_of_bijective
          (FiniteProjectiveModules.biprodLinearEquiv P Q).symm.bijective)).trans
            (J.formDualProdEquiv P.obj Q.obj).symm }

/-- The defining formula of `kZeroDual`. -/
private theorem kZeroDual_of (P : (finiteProjectiveModules R).FullSubcategory) :
    hJ.kZeroDual (.of P) = .of (hJ.formDualObj P) :=
  SplitK0.lift_of.{u} _ P

/-- **The duality involution** `[P] ↦ [DP]` on the group `K₀(R)` of finitely generated projective
left modules, for an invertible coefficient. -/
def kZeroInvolution :
    ModuleWithInvolution ℤ (SplitK0.{u} (finiteProjectiveModules R).FullSubcategory) where
  toAddMonoidHom := hJ.kZeroDual
  involutive' x := by
    suffices hJ.kZeroDual.comp hJ.kZeroDual = .id _ from DFunLike.congr_fun this x
    ext P
    rw [AddMonoidHom.comp_apply, kZeroDual_of, kZeroDual_of, AddMonoidHom.id_apply]
    exact SplitK0.of_eq_of_linearEquiv (J.formDualEvalEquiv hJ.bijective_secondAction).symm
  smul_comm' r s x := by
    rw [map_zsmul, map_zsmul, map_zsmul, map_zsmul, smul_comm]

/-- The duality involution sends the class of `P` to the class of `DP`. -/
@[simp]
theorem kZeroInvolution_of (P : (finiteProjectiveModules R).FullSubcategory) :
    hJ.kZeroInvolution (.of P) = .of (hJ.formDualObj P) :=
  hJ.kZeroDual_of P

end IsInvertible

namespace SymmetricGrothendieckWittGroup

/-! ### The hyperbolic map -/

/-- **The hyperbolic map** `K₀(R) → GW₀(R; M)`, `[P] ↦ [H(P)]`. -/
def hyperbolicHom : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory →+
    J.SymmetricGrothendieckWittGroup :=
  SplitK0.lift
    { obj P := mk (hyperbolic hJ P.obj)
      map_iso _ _ e := mk_eq_mk_of_isIsometric <|
        isIsometric_hyperbolic_congr hJ ((finiteProjectiveModules R).ι.mapIso e).toLinearEquiv
      map_biprod P Q := by
        rw [← mk_orthogonalSum]
        exact mk_eq_mk_of_isIsometric <| (isIsometric_hyperbolic_congr hJ
          (FiniteProjectiveModules.biprodLinearEquiv P Q)).trans
            (isIsometric_hyperbolic_prod hJ P.obj Q.obj) }

/-- The hyperbolic map sends the class of `P` to the class of `H(P)`. -/
@[simp]
theorem hyperbolicHom_of (P : (finiteProjectiveModules R).FullSubcategory) :
    hyperbolicHom hJ (.of P) = mk (hyperbolic hJ P.obj) :=
  SplitK0.lift_of.{u} _ P

/-- The hyperbolic map is constant on the orbits of the duality involution: `H(DP)` is isometric to
`H(P)`. -/
@[simp]
theorem hyperbolicHom_kZeroInvolution
    (x : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory) :
    hyperbolicHom hJ (hJ.kZeroInvolution x) = hyperbolicHom hJ x := by
  suffices (hyperbolicHom hJ).comp hJ.kZeroInvolution.toAddMonoidHom = hyperbolicHom hJ from
    DFunLike.congr_fun this x
  ext P
  rw [AddMonoidHom.comp_apply, coe_toAddMonoidHom, hJ.kZeroInvolution_of, hyperbolicHom_of,
    hyperbolicHom_of]
  exact mk_eq_mk_of_isIsometric (isIsometric_hyperbolic_formDual hJ P.obj)

/-- **The hyperbolic map on coinvariants** `K₀(R)_{C₂} → GW₀(R; M)`, for the duality involution on
`K₀(R)`. -/
def hyperbolicCoinvariantsHom :
    hJ.kZeroInvolution.Coinvariants →+ J.SymmetricGrothendieckWittGroup :=
  Coinvariants.lift _ (hyperbolicHom hJ) (hyperbolicHom_kZeroInvolution hJ)

/-- The hyperbolic map on coinvariants is induced by the hyperbolic map. -/
@[simp]
theorem hyperbolicCoinvariantsHom_mk (x : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory) :
    hyperbolicCoinvariantsHom hJ (Coinvariants.mk _ x) = hyperbolicHom hJ x :=
  Coinvariants.lift_mk _ _ _ x

/-! ### The forgetful map -/

variable (J) in
/-- **The forgetful map** `GW₀(R; M) → K₀(R)`, which sends the class of a form to the class of its
underlying module. -/
def forget : J.SymmetricGrothendieckWittGroup →+
    SplitK0.{u} (finiteProjectiveModules R).FullSubcategory :=
  lift (fun X ↦ .of (FiniteProjectiveModules.of R X.carrier))
    (fun X Y ↦ SplitK0.of_eq_add_of_linearEquiv_prod (.refl R (X.carrier × Y.carrier)))
    fun _ _ h ↦ SplitK0.of_eq_of_linearEquiv (isIsometric_iff.1 h).choose

/-- The forgetful map sends the class of a form to the class of its underlying module. -/
@[simp]
theorem forget_mk (X : J.NonsingularSymmetricForm) :
    forget J (mk X) = .of (FiniteProjectiveModules.of R X.carrier) :=
  lift_mk ..

/-- The classes of underlying modules of forms are invariant under duality: a nonsingular form
identifies its module with the dual. -/
@[simp]
theorem kZeroInvolution_forget (x : J.SymmetricGrothendieckWittGroup) :
    hJ.kZeroInvolution (forget J x) = forget J x := by
  suffices hJ.kZeroInvolution.toAddMonoidHom.comp (forget J) = forget J from
    DFunLike.congr_fun this x
  ext X
  rw [AddMonoidHom.comp_apply, coe_toAddMonoidHom, forget_mk, hJ.kZeroInvolution_of]
  exact SplitK0.of_eq_of_linearEquiv X.form.symm

/-- The module underlying `H(P)` has class `[P] + [DP]`: the composite of the hyperbolic and the
forgetful map is the norm of the duality involution. -/
@[simp]
theorem forget_hyperbolicHom (x : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory) :
    forget J (hyperbolicHom hJ x) = hJ.kZeroInvolution.norm x := by
  suffices (forget J).comp (hyperbolicHom hJ) = hJ.kZeroInvolution.norm from
    DFunLike.congr_fun this x
  ext P
  rw [AddMonoidHom.comp_apply, hyperbolicHom_of, forget_mk, norm_apply, hJ.kZeroInvolution_of]
  exact SplitK0.of_eq_add_of_linearEquiv_prod (.refl R (P.obj × J.FormDual P.obj))

/-! ### The exact sequence -/

/-- The class of a metabolic form lies in the range of the hyperbolic map. -/
theorem mk_mem_range_hyperbolicHom {X : J.NonsingularSymmetricForm} (hX : IsMetabolic X) :
    mk X ∈ (hyperbolicHom hJ).range := by
  obtain ⟨N, hN⟩ := isMetabolic_iff.1 hX
  obtain ⟨U, hU⟩ := hN.isComplemented
  have : Module.Finite R N := .of_isCompl hU
  have : Module.Projective R N := .of_isCompl hU
  exact ⟨.of (FiniteProjectiveModules.of R N),
    (hyperbolicHom_of hJ _).trans (mk_eq_mk_hyperbolic hJ hN).symm⟩

/-- **Exactness at `GW₀(R; M)`**: an element has Witt class zero if and only if it is in the image
of the hyperbolic map. -/
theorem exact_hyperbolicHom_toSymmetricWittGroup :
    Function.Exact (hyperbolicHom hJ) (toSymmetricWittGroup J) := by
  refine fun x ↦ ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨A, B, hA, hB, rfl⟩ := toSymmetricWittGroup_eq_zero_iff.1 hx
    exact sub_mem (mk_mem_range_hyperbolicHom hJ hA) (mk_mem_range_hyperbolicHom hJ hB)
  · rintro ⟨y, rfl⟩
    suffices (toSymmetricWittGroup J).comp (hyperbolicHom hJ) = 0 from DFunLike.congr_fun this y
    ext P
    rw [AddMonoidHom.comp_apply, hyperbolicHom_of, toSymmetricWittGroup_mk, zero_apply]
    exact SymmetricWittGroup.mk_eq_zero_of_isMetabolic (isMetabolic_hyperbolic hJ P.obj)

/-- **The sequence** `K₀(R)_{C₂} → GW₀(R; M) → W(R; M)` **is exact.** Its second map is surjective
by `toSymmetricWittGroup_surjective`. -/
theorem exact_hyperbolicCoinvariantsHom_toSymmetricWittGroup :
    Function.Exact (hyperbolicCoinvariantsHom hJ) (toSymmetricWittGroup J) := fun x ↦
  (exact_hyperbolicHom_toSymmetricWittGroup hJ x).trans <| by
    simp [Set.mem_range, (Coinvariants.mk_surjective hJ.kZeroInvolution).exists]

end SymmetricGrothendieckWittGroup

end TauCeti.ModuleWithInvolution
