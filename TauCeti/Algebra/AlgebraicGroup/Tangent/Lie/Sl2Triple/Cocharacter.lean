/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Weights
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
public import TauCeti.Algebra.AlgebraicGroup.OppositeRootRelation
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.Coroot.Simple
public import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Differential
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Sl2Triple.Basic
public import TauCeti.Algebra.Lie.AdjointAction.GradingAut
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Differential
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Centralizer
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Centralizer
import TauCeti.Algebra.Lie.Sl2.Spectrum

/-!
# The cocharacter of an `sl₂` triple and its weight decomposition

An `sl₂` triple `t : IsSl2Triple h e f` in `Lie(G)` grades `Lie(G)` into the `(n : k)`-eigenspaces
`𝔤(n)` of `ad h`. Composing `IsSl2Triple.sl2CoordinateMap : H ⟶ O(SL₂)` with
`SpecialLinear.simpleCorootCocharacter 1 k 0` upgrades this grading to `G = Spec H` via
`IsSl2Triple.cocharacter : H →ₐc[k] k[T;T⁻¹]`, whose unit tangent differential is `h`.
On any `H`-comodule the `m`-weight space equals the `(m : k)`-eigenspace of `h`
(`cocharacterWeightSpace_cocharacter_eq_eigenspace`), so `t.cocharacter` acts on
eigenspaces via `s ^ m` (`basePointsRepresentation_pointsHom_cocharacter_of_mem_eigenspace`) and
its adjoint action on `Lie(G)` is `TauCeti.gradingAut`
(`adDerivationLieEquiv_pointsHom_cocharacter`); in particular its value at `s` fixes `h` and scales
`e` by `s ^ 2` (`adjointRepresentation_pointsHom_cocharacter_h`,
`adjointRepresentation_pointsHom_cocharacter_e`). Moreover, `P_G(t.cocharacter)`,
`U_G(t.cocharacter)`, and `Z_G(t.cocharacter)` have Lie algebras spanned by `𝔤(n)` for `0 ≤ n`,
`0 < n`, and `n = 0`; `Z_G(t.cocharacter)` lies in `C_G(h)` with the same Lie algebra;
`t.symm.cocharacter = t.cocharacter.oppositeCocharacter`; adjoint conjugation by a rational
point `g` corresponds to `BialgHom.conjCocharacter g`; and a rational point whose adjoint action
fixes `h` commutes with the values of `t.cocharacter` (`commute_pointsHom_cocharacter`). Since `e`
has weight `2`, `t.cocharacter` is never central (`not_isCentralPoint_cocharacter`).
If `h`, `e` and `f` are the tangent vectors of homomorphisms `l : 𝔾ₘ → G` and `x`, `y : 𝔾ₐ → G`,
then these satisfy the relation between opposite root groups (`hasOppositeRootRelation`).

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed., §7; B. Conrad, O. Gabber, G. Prasad,
  *Pseudo-reductive Groups*, 2nd ed., §2.1.
* D. H. Collingwood and W. M. McGovern, *Nilpotent Orbits in Semisimple Lie Algebras*, §3.3, §3.8.
* J. E. Humphreys, *Conjugacy Classes in Semisimple Algebraic Groups*, AMS, 1995, §8.4.
-/

public section

open CategoryTheory LieAlgebra TauCeti TauCeti.Cocharacter WithConv
open scoped LaurentPolynomial TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace IsSl2Triple

universe u w

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {h e f : Derivation k H (Bialgebra.CounitAlgebra k H k)}

/-- **The cocharacter `𝔾ₘ ⟶ G` attached to an `sl₂` triple.** For finite-type `H` over a
characteristic-zero field `k`, `t.cocharacter` restricts `t.sl2CoordinateMap` along
`SpecialLinear.simpleCorootCocharacter 1 k 0` (`u ↦ diag(u, u⁻¹)`), so its unit tangent
differential is `h` (`derivationComp_cocharacter_unit`). -/
noncomputable def cocharacter (t : IsSl2Triple h e f) : H →ₐc[k] LaurentPolynomial k :=
  (SpecialLinear.simpleCorootCocharacter 1 k 0).comp t.sl2CoordinateMap.hom

/-- Unfolding `t.cocharacter` via `simpleCorootCocharacter 1 k 0` and `t.sl2CoordinateMap`. -/
theorem cocharacter_def (t : IsSl2Triple h e f) : t.cocharacter =
    (SpecialLinear.simpleCorootCocharacter 1 k 0).comp t.sl2CoordinateMap.hom := (rfl)

/-- Differential of `t.cocharacter` on tangent vectors of `𝔾ₘ`. -/
@[simp] theorem derivationComp_cocharacter (t : IsSl2Triple h e f)
    (d : Derivation k (LaurentPolynomial k) (Bialgebra.CounitAlgebra k (LaurentPolynomial k) k)) :
    derivationComp (B := k) t.cocharacter d = MultiplicativeGroup.tangentLinearEquiv d • h := by
  rw [cocharacter_def, derivationComp_comp, LinearMap.comp_apply,
    SpecialLinear.derivationComp_simpleCorootCocharacter, map_smul,
    t.derivationComp_sl2CoordinateMap_symm, Fin.castSucc_zero, Fin.succ_zero_eq_one,
    t.isSl2TripleOrZero.toLieHom_singleSubSingle k]

/-- The unit tangent vector of `𝔾ₘ` maps under `t.cocharacter` to `h`. -/
theorem derivationComp_cocharacter_unit (t : IsSl2Triple h e f) :
    derivationComp (B := k) t.cocharacter
        ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1) = h := by
  rw [t.derivationComp_cocharacter, LinearEquiv.apply_symm_apply, one_smul]

/-- **The relation of `SL₂` from an `sl₂`-triple.** Let `x`, `y : 𝔾ₐ → G` be homomorphisms and let
`l : 𝔾ₘ → G` be a cocharacter. If the tangent vectors of `l`, `x` and `y` form an `sl₂`-triple, then
`x(a) y(b) = y(b / p) l(p) x(a / p)` whenever `p = 1 + a b` is a unit. -/
theorem hasOppositeRootRelation {x y : H →ₐc[k] SymmetricAlgebra k k}
    {l : H →ₐc[k] LaurentPolynomial k}
    (t : IsSl2Triple
      (derivationComp (B := k) l (MultiplicativeGroup.tangentLinearEquiv.symm 1))
      (derivationComp (B := k) x (AdditiveGroup.gaTangentLinearEquiv.symm 1))
      (derivationComp (B := k) y (AdditiveGroup.gaTangentLinearEquiv.symm 1)))
    (A : Type w) [CommRing A] [Algebra k A] : x.HasOppositeRootRelation y l (1 : A) := by
  -- All three homomorphisms factor through `SL₂ → G`, since they are determined by their tangent
  -- vectors.
  have hx := BialgHom.eq_iff_derivationComp_gaTangentLinearEquiv_symm_one.mpr
    t.derivationComp_sl2CoordinateMap_rootSubgroup_zero_one
  have hy := BialgHom.eq_iff_derivationComp_gaTangentLinearEquiv_symm_one.mpr
    t.derivationComp_sl2CoordinateMap_rootSubgroup_one_zero
  have hl := BialgHom.eq_of_derivationComp_eq t.derivationComp_cocharacter_unit
  have h := (SpecialLinear.hasOppositeRootRelation_simpleCorootCocharacter (R := k) (0 : Fin 1) A)
    |>.comp t.sl2CoordinateMap.hom
  rwa [← CommHopfAlgCat.hom_comp, ← CommHopfAlgCat.hom_comp, ← cocharacter_def, hx, hy, hl] at h

/-- **Naturality of `t.cocharacter`** along a morphism of finite-type affine groups. -/
theorem cocharacter_map {H' : Type u} [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
    (t : IsSl2Triple h e f) (ψ : CommHopfAlgCat.of k H' ⟶ CommHopfAlgCat.of k H)
    (hψ : derivationCompLieHom (B := k) ψ.hom h ≠ 0) :
    (t.map (derivationCompLieHom (B := k) ψ.hom) hψ).cocharacter = t.cocharacter.comp ψ.hom := by
  rw [cocharacter_def, t.sl2CoordinateMap_map ψ hψ, CommHopfAlgCat.hom_comp, ← BialgHom.comp_assoc,
    ← cocharacter_def]

/-- **Opposite triple gives the opposite cocharacter.** Reversing `(h, e, f)` to `(-h, f, e)`
inverts the attached cocharacter `𝔾ₘ ⟶ G`. -/
theorem cocharacter_symm (t : IsSl2Triple h e f) :
    t.symm.cocharacter = t.cocharacter.oppositeCocharacter := by
  apply BialgHom.eq_of_derivationComp_eq
  rw [t.symm.derivationComp_cocharacter_unit,
    t.cocharacter.oppositeCocharacter_eq_comp_domCongrBialgEquiv_neg, derivationComp_comp,
    LinearMap.comp_apply, MultiplicativeGroup.derivationComp_invert, map_neg,
    t.derivationComp_cocharacter_unit]

/-- **Conjugation compatibility of `t.cocharacter`.** Conjugating an `sl₂` triple by the adjoint
action of a rational point `g` conjugates its attached cocharacter via `BialgHom.conjCocharacter`.
-/
theorem cocharacter_adDerivationLieEquiv (t : IsSl2Triple h e f) (g : WithConv (H →ₐ[k] k)) :
    (t.mapLieEquiv (Derivation.adDerivationLieEquiv k
        (Derivation.pointInCounitAlgebra k g))).cocharacter = t.cocharacter.conjCocharacter g := by
  rw [cocharacter_def, cocharacter_def]
  have hs := BialgHom.comp_smul_hom_eq_conjCocharacter (H := CommHopfAlgCat.of k H)
    (SpecialLinear.simpleCorootCocharacter 1 k 0) g t.sl2CoordinateMap
  rwa [t.smul_sl2CoordinateMap (H := CommHopfAlgCat.of k H) g] at hs

/-- **A rational point `g` such that `Ad(g)` fixes `h` commutes with the values of
`t.cocharacter`.** -/
theorem commute_pointsHom_cocharacter (t : IsSl2Triple h e f) {g : WithConv (H →ₐ[k] k)}
    (hg : Derivation.adDerivation k (Derivation.pointInCounitAlgebra k g) h = h) (s : kˣ) :
    Commute g (Cocharacter.pointsHom k t.cocharacter s) := by
  refine t.cocharacter.commute_pointsHom_of_mem_levi
    ((BialgHom.conjCocharacter_eq_self_iff _ _).1 ?_) s
  rwa [BialgHom.conjCocharacter_eq_self_iff_adDerivation, t.derivationComp_cocharacter_unit]

/-- **Weight spaces of `t.cocharacter` are `h`-eigenspaces** on every `H`-comodule `V`. -/
theorem cocharacterWeightSpace_cocharacter_eq_eigenspace (t : IsSl2Triple h e f) (V : Type w)
    [AddCommGroup V] [Module k V] [Comodule k H V] (m : ℤ) :
    t.cocharacter.cocharacterWeightSpace V m =
      Module.End.eigenspace (Comodule.differential (R := k) (H := H) (M := V) h) (m : k) := by
  rw [t.cocharacter.cocharacterWeightSpace_eq_eigenspace V m, t.derivationComp_cocharacter_unit]

/-- **Point action on eigenspaces.** For every `H`-comodule `V` and every unit `s : kˣ`, the point
`t.cocharacter(s)` acts on the `(m : k)`-eigenspace of `Comodule.differential h` by `s ^ m`. -/
theorem basePointsRepresentation_pointsHom_cocharacter_of_mem_eigenspace (t : IsSl2Triple h e f)
    (V : Type w) [AddCommGroup V] [Module k V] [Comodule k H V] (s : kˣ) {m : ℤ} {v : V}
    (hv : v ∈ Module.End.eigenspace (Comodule.differential (R := k) (H := H) (M := V) h) (m : k)) :
    Comodule.basePointsRepresentation (H := H) V (Cocharacter.pointsHom k t.cocharacter s) v =
      ((s ^ m : kˣ) : k) • v :=
  t.cocharacter.basePointsRepresentation_pointsHom_of_mem_cocharacterWeightSpace s
    ((t.cocharacterWeightSpace_cocharacter_eq_eigenspace V m).symm ▸ hv)

/-- **Adjoint weight spaces of `t.cocharacter` are `ad h`-eigenspaces.** -/
theorem adjointWeightSpace_cocharacter_eq_eigenspace (t : IsSl2Triple h e f) (m : ℤ) :
    Derivation.adjointWeightSpace
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).toBialgHom.comp t.cocharacter)
        (Multiplicative.ofAdd m) =
      Module.End.eigenspace (ad k (Module.Dual k (Bialgebra.CotangentSpace k H))
        ((Derivation.cotangentDualLieEquiv (R := k) (H := H)).symm h)) (m : k) := by
  rw [t.cocharacter.adjointWeightSpace_cocharacter_eq_eigenspace m,
    t.derivationComp_cocharacter_unit]

/-- Transporting the `n`-adjoint weight space of `t.cocharacter` across `cotangentLinearEquiv`
yields the `(n : k)`-eigenspace of `ad h` on `Lie(G)`. -/
theorem map_cotangentLinearEquiv_adjointWeightSpace (t : IsSl2Triple h e f) (n : ℤ) :
    Submodule.map (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k) : _ →ₗ[k] _)
        (Derivation.adjointWeightSpace
          ((AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).toBialgHom.comp t.cocharacter)
          (Multiplicative.ofAdd n)) =
      Module.End.eigenspace (ad k (Derivation k H (Bialgebra.CounitAlgebra k H k)) h) (n : k) := by
  rw [t.cocharacter.map_cotangentLinearEquiv_adjointWeightSpace_cocharacter n,
    t.derivationComp_cocharacter_unit]

/-- **The integer eigenspaces of `ad h` on `Lie(G)` form an internal direct sum.** -/
theorem isInternal_eigenspace_ad (t : IsSl2Triple h e f) :
    DirectSum.IsInternal fun j : ℤ ↦
      Module.End.eigenspace (ad k (Derivation k H (Bialgebra.CounitAlgebra k H k)) h) (j : k) := by
  simpa only [LieAlgebra.ad_eq_toEnd] using TauCeti.isInternal_eigenspace_toEnd_intCast
    (M := Derivation k H (Bialgebra.CounitAlgebra k H k)) t

/-- **The adjoint action of `t.cocharacter` at `s : kˣ` is the grading automorphism
`TauCeti.gradingAut`.** -/
theorem adDerivationLieEquiv_pointsHom_cocharacter (t : IsSl2Triple h e f) (s : kˣ) :
    Derivation.adDerivationLieEquiv k (Derivation.pointInCounitAlgebra (CommAlgCat.of k k)
        (Cocharacter.pointsHom k t.cocharacter s)) =
      TauCeti.gradingAut t.isInternal_eigenspace_ad s := by
  let _ := Derivation.adjointComodule (R := k) (H := H); apply LieEquiv.ext; intro d
  refine LinearMap.congr_fun (TauCeti.eq_gradingAut t.isInternal_eigenspace_ad
    (φ := (Derivation.adDerivationLieEquiv k (Derivation.pointInCounitAlgebra (CommAlgCat.of k k)
      (Cocharacter.pointsHom k t.cocharacter s))).toLinearEquiv.toLinearMap) fun j y hy ↦ ?_) d
  obtain ⟨x, rfl⟩ := (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).surjective y
  rw [← t.map_cotangentLinearEquiv_adjointWeightSpace j, Submodule.mem_map_equiv,
    LinearEquiv.symm_apply_apply, t.cocharacter.adjointWeightSpace_eq_cocharacterWeightSpace,
    t.cocharacterWeightSpace_cocharacter_eq_eigenspace] at hy
  have hact := t.basePointsRepresentation_pointsHom_cocharacter_of_mem_eigenspace
    (Module.Dual k (Bialgebra.CotangentSpace k H)) s hy
  have hend := Derivation.tangentScalarExtensionEquiv_adjointComodule_endOfPoint
    (R := k) (H := H) (CommAlgCat.of k k) (Cocharacter.pointsHom k t.cocharacter s) (1 ⊗ₜ[k] x)
  rw [Comodule.endOfPoint_tmul, one_smul,
    Comodule.endOfPoint_one_tmul_eq_one_tmul_basePointsRepresentation, hact] at hend
  simp_rw [Derivation.tangentScalarExtensionEquiv_one_tmul_self] at hend; rw [map_smul] at hend
  rw [LinearEquiv.coe_toLinearMap, LieEquiv.coe_toLinearEquiv,
    Derivation.adDerivationLieEquiv_apply]; exact hend.symm

/-- The values of `t.cocharacter` fix the neutral element `h` under the adjoint action. -/
-- Match the adjoint action before `Derivation.adjointRepresentation_apply` unfolds it.
@[simp↓]
theorem adjointRepresentation_pointsHom_cocharacter_h (t : IsSl2Triple h e f) (s : kˣ) :
    Derivation.adjointRepresentation k H k (Cocharacter.pointsHom k t.cocharacter s) h = h := by
  rw [← Derivation.adDerivationLieEquiv_pointInCounitAlgebra,
    t.adDerivationLieEquiv_pointsHom_cocharacter, gradingAut_apply_self]

/-- The value of `t.cocharacter` at `s` scales the nilpositive element `e` by `s ^ 2` under the
adjoint action. -/
-- Match the adjoint action before `Derivation.adjointRepresentation_apply` unfolds it.
@[simp↓]
theorem adjointRepresentation_pointsHom_cocharacter_e (t : IsSl2Triple h e f) (s : kˣ) :
    Derivation.adjointRepresentation k H k (Cocharacter.pointsHom k t.cocharacter s) e =
      ((s ^ 2 : kˣ) : k) • e := by
  rw [← Derivation.adDerivationLieEquiv_pointInCounitAlgebra,
    t.adDerivationLieEquiv_pointsHom_cocharacter,
    gradingAut_apply_of_mem t.isInternal_eigenspace_ad s (j := 2)
      (by simpa using t.lie_h_e_smul k)]
  -- The weight `2` is an integer exponent in `gradingAut` and a natural number in the statement.
  norm_cast

/-- **The underlying submodule of `Lie(P_G(t.cocharacter))` is the supremum of the
`(n : k)`-eigenspaces of `ad h` on `Lie(G)` for `0 ≤ n`.** -/
theorem lieSubalgebra_parabolicDefiningHopfIdeal_cocharacter (t : IsSl2Triple h e f) :
    ((parabolicDefiningHopfIdeal t.cocharacter).lieSubalgebra (B := k)).toSubmodule =
      ⨆ (n : ℤ) (_ : 0 ≤ n), Module.End.eigenspace
        (ad k (Derivation k H (Bialgebra.CounitAlgebra k H k)) h) (n : k) := by
  rw [t.cocharacter.lieSubalgebra_parabolicDefiningHopfIdeal_eq_iSup_eigenspace,
    t.derivationComp_cocharacter_unit]

/-- **The underlying submodule of `Lie(U_G(t.cocharacter))` is the supremum of the
`(n : k)`-eigenspaces of `ad h` on `Lie(G)` for `0 < n`.** -/
theorem lieSubalgebra_unipotentDefiningHopfIdeal_cocharacter (t : IsSl2Triple h e f) :
    (t.cocharacter.unipotentDefiningHopfIdeal.lieSubalgebra (B := k)).toSubmodule =
      ⨆ (n : ℤ) (_ : 0 < n), Module.End.eigenspace
        (ad k (Derivation k H (Bialgebra.CounitAlgebra k H k)) h) (n : k) := by
  rw [t.cocharacter.lieSubalgebra_unipotentDefiningHopfIdeal_eq_iSup_eigenspace,
    t.derivationComp_cocharacter_unit]

/-- **The underlying submodule of `Lie(Z_G(t.cocharacter))` is the zero eigenspace of `ad h`
on `Lie(G)`.** -/
theorem lieSubalgebra_leviDefiningHopfIdeal_cocharacter (t : IsSl2Triple h e f) :
    ((leviDefiningHopfIdeal t.cocharacter).lieSubalgebra (B := k)).toSubmodule =
      Module.End.eigenspace (ad k (Derivation k H (Bialgebra.CounitAlgebra k H k)) h) 0 := by
  rw [t.cocharacter.lieSubalgebra_leviDefiningHopfIdeal_eq_eigenspace,
    t.derivationComp_cocharacter_unit]

/-- **The cocharacter of an `sl₂` triple is not central**: it has weight `2` on `e`. -/
theorem not_isCentralPoint_cocharacter (t : IsSl2Triple h e f) :
    ¬HopfAlgebra.IsCentralPoint (toConv t.cocharacter.toAlgHom) := by
  intro hc
  -- If it is central, its Levi subgroup is `G`, so `ad h` is zero on `Lie(G)`.
  have hL := t.lieSubalgebra_leviDefiningHopfIdeal_cocharacter
  rw [t.cocharacter.leviDefiningHopfIdeal_eq_bot_iff_isCentralPoint.2 hc,
    HopfIdeal.lieSubalgebra_bot] at hL
  have he : ⁅h, e⁆ = 0 := by
    rw [← ad_apply k, ← zero_smul k e, ← Module.End.mem_eigenspace_iff, ← hL]
    exact Submodule.mem_top
  rw [t.lie_h_e_nsmul, ← ofNat_smul_eq_nsmul k] at he
  exact t.e_ne_zero ((smul_eq_zero_iff_right two_ne_zero).1 he)

/-- **The dynamic Levi subgroup `Z_G(t.cocharacter)` and the centralizer `C_G(h)` have the same
tangent Lie algebra.** -/
theorem lieSubalgebra_leviDefiningHopfIdeal_cocharacter_eq_centralizerHopfIdeal
    (t : IsSl2Triple h e f) :
    (leviDefiningHopfIdeal t.cocharacter).lieSubalgebra (B := k) =
      (centralizerHopfIdeal H
        ((Derivation.cotangentDualLieEquiv (R := k) (H := H)).symm h)).lieSubalgebra (B := k) := by
  simpa only [t.derivationComp_cocharacter_unit] using
    t.cocharacter.lieSubalgebra_leviDefiningHopfIdeal_eq_centralizerHopfIdeal

/-- **The dynamic Levi subgroup `Z_G(t.cocharacter)` is a closed subgroup scheme of the
centralizer `C_G(h)`** (contravariantly, the centralizer ideal lies in the Levi ideal). -/
theorem centralizerHopfIdeal_le_leviDefiningHopfIdeal_cocharacter (t : IsSl2Triple h e f) :
    centralizerHopfIdeal H ((Derivation.cotangentDualLieEquiv (R := k) (H := H)).symm h) ≤
      leviDefiningHopfIdeal t.cocharacter := by
  simpa only [t.derivationComp_cocharacter_unit] using
    t.cocharacter.centralizerHopfIdeal_le_leviDefiningHopfIdeal

end IsSl2Triple
