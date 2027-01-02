/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Involution.GrothendieckWitt.Basic
public import TauCeti.Algebra.Module.Involution.SplitK0
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.StableEquivalent
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.Algebra.Module.Submodule.Finite

/-!
# The hyperbolic sequence of the symmetric Grothendieck–Witt group

Let `J` be an invertible module with involution on `M` over a ring `R`, and write
`D P = Hom_R(P, M)` for the coefficient dual of a left module. Duality induces an involution
`[P] ↦ [DP]` of the group `K₀(R)` of finitely generated projective left `R`-modules,
`TauCeti.ModuleWithInvolution.IsInvertible.splitK0Involution`. The hyperbolic form `H(P)` on
`P ⊕ DP` gives a homomorphism from `K₀(R)` to the symmetric Grothendieck–Witt group `GW₀(R; M)`, and
since `H(DP)` is isometric to `H(P)`, it factors through the coinvariants of this involution. This
file proves that the sequence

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

* `TauCeti.ModuleWithInvolution.SymmetricGrothendieckWittGroup.hyperbolicHom` and
  `TauCeti.ModuleWithInvolution.SymmetricGrothendieckWittGroup.hyperbolicCoinvariantsHom`: the
  hyperbolic map on `K₀(R)` and on its coinvariants.
* `TauCeti.ModuleWithInvolution.SymmetricGrothendieckWittGroup.forget`: the forgetful map.

## Main results

In the namespace `TauCeti.ModuleWithInvolution.SymmetricGrothendieckWittGroup`:

* `exact_hyperbolicHom_toSymmetricWittGroup` and
  `exact_hyperbolicCoinvariantsHom_toSymmetricWittGroup`: exactness at `GW₀(R; M)`.
* `splitK0Involution_forget`: the class of the underlying module is invariant under duality.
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
theorem hyperbolicHom_splitK0Involution
    (x : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory) :
    hyperbolicHom hJ (hJ.splitK0Involution x) = hyperbolicHom hJ x := by
  suffices (hyperbolicHom hJ).comp hJ.splitK0Involution.toAddMonoidHom = hyperbolicHom hJ from
    DFunLike.congr_fun this x
  ext P
  rw [AddMonoidHom.comp_apply, coe_toAddMonoidHom, hJ.splitK0Involution_of, hyperbolicHom_of,
    hyperbolicHom_of]
  -- By definition, the module underlying `hJ.formDualObj P` is `J.FormDual P.obj`.
  exact mk_eq_mk_of_isIsometric (isIsometric_hyperbolic_formDual hJ P.obj)

/-- **The hyperbolic map on coinvariants** `K₀(R)_{C₂} → GW₀(R; M)`, for the duality involution on
`K₀(R)`. -/
def hyperbolicCoinvariantsHom :
    hJ.splitK0Involution.Coinvariants →+ J.SymmetricGrothendieckWittGroup :=
  Coinvariants.lift _ (hyperbolicHom hJ) (hyperbolicHom_splitK0Involution hJ)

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
  -- By `orthogonalSum_carrier`, the module underlying `X.orthogonalSum Y` is the product.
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
theorem splitK0Involution_forget (x : J.SymmetricGrothendieckWittGroup) :
    hJ.splitK0Involution (forget J x) = forget J x := by
  suffices hJ.splitK0Involution.toAddMonoidHom.comp (forget J) = forget J from
    DFunLike.congr_fun this x
  ext X
  rw [AddMonoidHom.comp_apply, coe_toAddMonoidHom, forget_mk, hJ.splitK0Involution_of]
  -- By definition, the module underlying the dual object is `J.FormDual X.carrier`.
  exact SplitK0.of_eq_of_linearEquiv X.form.symm

/-- The module underlying `H(P)` has class `[P] + [DP]`: the composite of the hyperbolic and the
forgetful map is the norm of the duality involution. -/
@[simp]
theorem forget_hyperbolicHom (x : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory) :
    forget J (hyperbolicHom hJ x) = hJ.splitK0Involution.norm x := by
  suffices (forget J).comp (hyperbolicHom hJ) = hJ.splitK0Involution.norm from
    DFunLike.congr_fun this x
  ext P
  rw [AddMonoidHom.comp_apply, hyperbolicHom_of, forget_mk, norm_apply, hJ.splitK0Involution_of]
  -- The module underlying `hyperbolic hJ P.obj` is this product, by `hyperbolic_carrier`.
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
    simp [Set.mem_range, (Coinvariants.mk_surjective hJ.splitK0Involution).exists]

end SymmetricGrothendieckWittGroup

end TauCeti.ModuleWithInvolution
