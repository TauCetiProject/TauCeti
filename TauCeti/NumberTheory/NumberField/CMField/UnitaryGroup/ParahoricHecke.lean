/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Parahoric
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke

/-!
# Split-place Hecke operators in parahoric coordinates

At a split place of a CM unitary group, the minuscule Hecke operator on spherical vectors
is a sum indexed by the two-block parahoric cosets of the local integral general linear
group. This form keeps the integral change of basis at each edge explicit.

This indexing is used in `New.Columns.HeckeEdges.heckeSplit_apply_rep` in
[lsernau/grh-lean, `New/UpperBound/Divisibility/HeckeEdges.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/HeckeEdges.lean
-/

public section

open DoubleCoset HeckeRing.GLn IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing
  Matrix NumberField TauCeti TauCeti.GeneralLinear TauCeti.finiteAdelicUnitaryGroup

namespace Representation

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {w : HeightOneSpectrum (𝓞 E)} {A V : Type*} [CommSemiring A] [AddCommMonoid V] [Module A V]

/-- On spherical vectors at `w`, the split-place Hecke operator is the sum over parahoric
cosets of the translates by `g ηⱼ`, for any choice of integral representatives `g`. -/
theorem splitHeckeOperator_apply_eq_finsum_parahoric
    (ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) V) (hw : w.conjPlace ≠ w)
    {ϖ : w.adicCompletionIntegers E} {π : (w.adicCompletion E)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {j : ℕ} {v : V}
    (hv : v ∈ ρ.splitSphericalVectors w hw)
    (g : GL (Fin n) (w.adicCompletionIntegers E) ⧸
      parahoricSubgroup (twoBlockLabel j) (maximalIdeal (w.adicCompletionIntegers E)) →
        GL (Fin n) (w.adicCompletionIntegers E)) (hg : ∀ q, QuotientGroup.mk (g q) = q) :
    ρ.splitHeckeOperator w hw j v =
      ∑ᶠ q, ρ (ofSplitPlace E (Fin n) w hw
        (GeneralLinearGroup.map (algebraMap _ (w.adicCompletion E)) (g q) *
          minusculeDiag π n j)) v := by
  let U := integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n)
  let d := minusculeDiag π n j
  let σ := ofSplitPlace E (Fin n) w hw
  obtain ⟨e, he⟩ := (Subgroup.isCosetSystem_out_mul U U d).exists_equiv
    (isCosetSystem_minusculeDiag_of_parahoric hϖ hπ hg)
  rw [splitHeckeOperator_apply_eq_finsum hw hϖ hπ j hv, ← finsum_comp_equiv e]
  refine finsum_congr fun q ↦ ?_
  let x := (q.out : GL (Fin n) (w.adicCompletion E)) * d
  let y := GeneralLinearGroup.map (algebraMap _ (w.adicCompletion E)) (g (e q)) * d
  have hyx : y⁻¹ * x ∈ U := QuotientGroup.eq.mp (he q)
  have hfix := (mem_splitSphericalVectors_iff hw).mp hv (σ (y⁻¹ * x))
    ((ofSplitPlace_mem_sphericalSubgroup_iff hw).2 hyx)
  calc
    ρ (σ x) v = ρ (σ (y * (y⁻¹ * x))) v := by rw [mul_inv_cancel_left]
    _ = ρ (σ y) v := by rw [map_mul, map_mul, mul_apply_eq_comp, hfix]

end Representation
