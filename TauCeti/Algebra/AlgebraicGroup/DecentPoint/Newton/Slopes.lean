/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.DecentPoint.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.BaseChange
public import TauCeti.RingTheory.Isocrystal.DecentBasis
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Points
import TauCeti.LinearAlgebra.Basis.SpanExtend

/-!
# Newton slopes of a decent point

Let `b ∈ G(L)` be a point of an affine group `G = Spec H` over `E`, for a field `L` with an
automorphism `σ` over `E`. On the scalar extension `L ⊗ V` of a representation `V` of `G`, the
composite `b σ : x ↦ b (σ x)` is a `σ`-semilinear map. In the motivating case it is the isocrystal
that `b` attaches to `V`.

If `b` is decent of period `r` with cocharacter `l`, then `(b σ) ^ r` multiplies a vector of weight
`n` for `l` that is fixed by `σ ^ r` by `π ^ n` (`TauCeti.IsDecentPoint.iterate_eq_zpow_smul`),
because the value `l(π)` multiplies every vector of weight `n` by `π ^ n`
(`TauCeti.Comodule.endOfPoint_eq_zpow_smul_of_mem_cocharacterWeightSpace`). Such vectors span
`L ⊗ V`, because `σ ^ r` fixes `l` and therefore commutes with the weight projections. So `L ⊗ V`
has a basis of weight vectors on which `(b σ) ^ r` is diagonal
(`TauCeti.IsDecentPoint.exists_basis_iterate_eq`), and the weights of `l` divided by `r` form a
tuple of Newton slopes of `b σ` on `L ⊗ V`, in the sense of `LinearMap.HasNewtonSlopes`
(`TauCeti.IsDecentPoint.exists_hasNewtonSlopes`).

For arbitrary `σ` and `π` a semilinear map may have several tuples of Newton slopes. If `L ⊗ V` is
finite-dimensional, `σ` fixes `π`, and `σ` preserves a valuation `v` of `L` with `v π ≠ 1`, as in
the motivating case, the tuple is unique up to order (`LinearMap.HasNewtonSlopes.card_filter_eq`).
In that setting `l` is `r` times the Newton point of `b`.

The proofs use no inverses in `G`, so the results are stated for a bialgebra `H`, that is, for the
points of an affine monoid.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §4.
-/

public section

open TensorProduct WithConv TauCeti.Cocharacter

namespace TauCeti

variable {E L H V : Type*}

/-- **A point that is the value of a cocharacter acts on weight vectors by powers.** If the point
`p ∈ G(L)` is `l(u)`, for a cocharacter `l` over `L` and a unit `u` of `L`, then it multiplies a
vector of weight `n` for `l` in `L ⊗ V` by `u ^ n`. -/
theorem Comodule.endOfPoint_eq_zpow_smul_of_mem_cocharacterWeightSpace [CommSemiring E]
    [CommSemiring L] [Algebra E L] [Semiring H] [Bialgebra E H] [AddCommMonoid V] [Module E V]
    [Comodule E H V] {l : L ⊗[E] H →ₐc[L] LaurentPolynomial L} {u : Lˣ}
    {p : WithConv (H →ₐ[E] L)} (hp : AlgHom.baseChangePointsMulEquiv p = pointsHom L l u) {n : ℤ}
    {x : L ⊗[E] V} (hx : letI := Comodule.baseChange (R := E) (H := H) (M := V) L
      x ∈ l.cocharacterWeightSpace (L ⊗[E] V) n) :
    Comodule.endOfPoint V p.ofConv x = ((u ^ n : Lˣ) : L) • x := by
  let _ := Comodule.baseChange (R := E) (H := H) (M := V) L
  have hl := Comodule.cancelBaseChange_endOfPoint_liftEquiv (K := L) p.ofConv ((1 : L) ⊗ₜ[L] x)
  rw [← AlgHom.baseChangePointsMulEquiv_apply_ofConv, hp,
    l.endOfPoint_pointsHom_tmul_of_mem_cocharacterWeightSpace u 1 hx, one_mul,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_self_eq_lid, TensorProduct.lid_tmul,
    TensorProduct.lid_tmul, one_smul] at hl
  exact hl.symm

namespace IsDecentPoint

variable [CommSemiring E] [Field L] [Algebra E L] [Semiring H] [Bialgebra E H]
variable [AddCommMonoid V] [Module E V] [Comodule E H V]
variable {σ : L ≃ₐ[E] L} {π : Lˣ} {b : WithConv (H →ₐ[E] L)} {r : ℕ}
variable {l : L ⊗[E] H →ₐc[L] LaurentPolynomial L}

/-- For a decent point `b` of period `r` with cocharacter `l`, the iterate `(b σ) ^ r` multiplies a
vector of weight `n` for `l` that is fixed by `σ ^ r` by `π ^ n`. -/
theorem iterate_eq_zpow_smul (h : IsDecentPoint σ π b r l) {n : ℤ} {x : L ⊗[E] V}
    (hx : letI := Comodule.baseChange (R := E) (H := H) (M := V) L
      x ∈ l.cocharacterWeightSpace (L ⊗[E] V) n) (hσ : (σ ^ r) • x = x) :
    (fun y ↦ Comodule.endOfPoint V b.ofConv (σ • y))^[r] x = ((π : L) ^ n) • x := by
  rw [Comodule.iterate_endOfPoint_smul, hσ,
    Comodule.endOfPoint_eq_zpow_smul_of_mem_cocharacterWeightSpace h.twistedNorm_eq hx,
    Units.val_zpow_eq_zpow_val]

/-- **A decent basis.** Let `b` be a decent point of period `r` with cocharacter `l`, and let `V` be
a representation with a basis of `L ⊗ V` indexed by `ι`. Then `L ⊗ V` has a basis indexed by `ι`
that consists of vectors of some weights `a i` for `l` and on which `(b σ) ^ r` is diagonal with
entries `π ^ a i`. -/
theorem exists_basis_iterate_eq {ι : Type*} (e : Module.Basis ι L (L ⊗[E] V))
    (h : IsDecentPoint σ π b r l) :
    letI := Comodule.baseChange (R := E) (H := H) (M := V) L
    ∃ (f : Module.Basis ι L (L ⊗[E] V)) (a : ι → ℤ), ∀ i,
      f i ∈ l.cocharacterWeightSpace (L ⊗[E] V) (a i) ∧
      (fun y ↦ Comodule.endOfPoint V b.ofConv (σ • y))^[r] (f i) = ((π : L) ^ a i) • f i := by
  let _ := Comodule.baseChange (R := E) (H := H) (M := V) L
  let S : Set (L ⊗[E] V) := {x | ∃ n : ℤ, x ∈ l.cocharacterWeightSpace (L ⊗[E] V) n ∧
    (σ ^ r) • x = x}
  have hS : Submodule.span L S = ⊤ := by
    refine eq_top_iff.2 fun x _ ↦ ?_
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
    | tmul s v =>
      obtain ⟨t, ht⟩ := (l.eventually_sum_cocharacterWeightProj ((1 : L) ⊗ₜ[E] v)).exists
      rw [TensorProduct.tmul_eq_smul_one_tmul, ← ht]
      refine Submodule.smul_mem _ _ (sum_mem fun n _ ↦ Submodule.subset_span
        ⟨n, l.cocharacterWeightProj_mem n _, ?_⟩)
      rw [BialgHom.smul_cocharacterWeightProj, h.scalarConjCocharacter_pow_eq,
        ScalarAut.smul_tmul, map_one]
  obtain ⟨f, hf⟩ := e.exists_forall_mem_of_span_eq_top hS
  choose a ha using hf
  exact ⟨f, a, fun i ↦ ⟨(ha i).1, h.iterate_eq_zpow_smul (ha i).1 (ha i).2⟩⟩

/-- **Newton slopes of a decent point.** For a decent point `b` of period `r` with cocharacter `l`,
the weights of `l` on a basis of weight vectors of `L ⊗ V`, divided by `r`, form a tuple of Newton
slopes of `b σ` on `L ⊗ V`. If `σ` fixes `π` and preserves a valuation `v` with `v π ≠ 1`, and the
basis is finite, then `LinearMap.HasNewtonSlopes.card_filter_eq` shows that every such tuple is this
one up to order. -/
theorem exists_hasNewtonSlopes {ι : Type*} (e : Module.Basis ι L (L ⊗[E] V))
    (h : IsDecentPoint σ π b r l) :
    letI := Comodule.baseChange (R := E) (H := H) (M := V) L
    ∃ (f : Module.Basis ι L (L ⊗[E] V)) (a : ι → ℤ),
      (∀ i, f i ∈ l.cocharacterWeightSpace (L ⊗[E] V) (a i)) ∧
      ((Comodule.endOfPoint V b.ofConv).comp
        (ScalarAut.semilinearMap (A := V) σ)).HasNewtonSlopes (π : L) fun i ↦ (a i / r : ℚ) := by
  obtain ⟨f, a, hf⟩ := h.exists_basis_iterate_eq e
  refine ⟨f, a, fun i ↦ (hf i).1, LinearMap.hasNewtonSlopes_iff.2 ⟨f, r, a, h.pos, fun i ↦ ?_,
    fun i ↦ ?_⟩⟩
  · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 h.pos.ne')]
  · rw [← (hf i).2]
    refine congrFun (congrArg (fun F ↦ F^[r]) (funext fun y ↦ ?_)) (f i)
    rw [LinearMap.comp_apply, ScalarAut.semilinearMap_apply]

end IsDecentPoint

end TauCeti
