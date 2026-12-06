/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Diffeomorphism.Group
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Geometry.Manifold.Diffeomorph.Basic

/-!
# The seam identities to every order

Let `φ` be a diffeomorphism of a manifold `M` and let `Y_φ = (ℝ × M) / ((t, x) ∼ (t + 1, φ⁻¹ x))`
be its mapping torus, with `X_φ = (ℝ / ℤ)_s × Y_φ`. A block almost complex structure on `X_φ`
descends from a vertical family `K_((s,t),x)` of almost complex structures on `T_x M` which is
periodic in `s`, `K_((s + 1, t), x) = K_((s, t), x)`, and satisfies the *seam identity*

`dφ⁻¹_x ∘ K_((s, t), x) = K_((s, t + 1), φ⁻¹ x) ∘ dφ⁻¹_x`

(`TauCeti.SmoothMappingTorus.suspensionAlmostComplexStructure`). Relative constructions prescribe
such families only over deck-invariant open subsets of `(ℝ × ℝ) × M`, with the seam identity
required there (`TauCeti.SmoothMappingTorus.exists_verticalFamily_iUnion`).

This file shows that the seam identity then holds for the whole time-jet of the family, to every
order. The statements concern an arbitrary family `A_(q, x)` of endomorphisms of the tangent
spaces of `M`, indexed by the time plane `q = (s, t) ∈ ℝ × ℝ`, so that they apply to vertical
complex structures, `A_(q, x) = K_(q, x)`, as well as to other prescribed vertical tensors. Fix `x`
and read the family over `x` as the map `q ↦ A_(q, x)` from the time plane to the endomorphisms of
`T_x M`. Its `k`-th iterated derivative `D^k A_(·, x)(q)`, a `k`-linear map on `ℝ × ℝ`
with values in `End(T_x M)`, is its jet of order `k` at `q`. If the seam identity holds at all times
near `q`, then for every `k`, all directions `m = (m₁, …, m_k)` and all `v ∈ T_x M`

`dφ⁻¹_x (D^k A_(·, x)(q)(m) v) = D^k A_(·, φ⁻¹ x)(q + (0, 1))(m) (dφ⁻¹_x v)`

(`TauCeti.SmoothMappingTorus.mfderiv_symm_iteratedFDeriv_apply_of_eventually`): the seam identity
for the jets, with the same conjugation by `dφ⁻¹_x` at every order. Near `q` the seam identity says
`A_(q' + (0, 1), φ⁻¹ x) = dφ⁻¹_x ∘ A_(q', x) ∘ (dφ⁻¹_x)⁻¹`, so the family over `φ⁻¹ x`, translated
by `(0, 1)`, is the family over `x` followed by a continuous linear automorphism of the space of
operators, conjugation by the invertible `dφ⁻¹_x`; iterated derivatives commute with translations
of the variable and with continuous linear equivalences. No smoothness of the family is needed.
The same holds on any open set `V`, deck-invariant or not
(`TauCeti.SmoothMappingTorus.mfderiv_symm_iteratedFDeriv_apply_of_isOpen`), where conversely the
identity of order zero is the seam identity itself, so the seam identity on `V` is equivalent to
the seam identity for the jets of every order on `V`
(`forall_mfderiv_symm_apply_iff_forall_mfderiv_symm_iteratedFDeriv_apply`, in the namespace
`TauCeti.SmoothMappingTorus`). The derivatives `∂_t^k A` in the time `t` alone satisfy the seam
identity too (`TauCeti.SmoothMappingTorus.mfderiv_symm_iteratedDeriv_apply_of_eventually`).
Periodicity in `s` passes to the jets by `Function.Periodic.iteratedFDeriv`.

When the seam identity holds everywhere, it propagates along the forward iterates of the seam:
`d(φ^(-k))_x ∘ A_(q, x) = A_(q + (0, k), φ^(-k) x) ∘ d(φ^(-k))_x` for `k ∈ ℕ`
(`TauCeti.SmoothMappingTorus.mfderiv_inv_pow_apply_eq_of_seam`). Together with periodicity in `s`,
the jets are then compatible with every deck transformation
`((s, t), x) ↦ ((s + n, t + k), φ^(-k) x)` of the covering `(ℝ × ℝ) × M → X_φ`: the jet at
`(q + (n, k), φ^(-k) x)` is the jet at `(q, x)` conjugated by `d(φ^(-k))_x`
(`TauCeti.SmoothMappingTorus.mfderiv_inv_pow_iteratedFDeriv_apply_of_seam`); exchanging the two
points covers `k < 0`. So the time-jets at the seams `t ∈ ℤ` of the mapping torus are all
determined by the jets at `t = 0`, through the seam rule.

## Main results

All declarations are in the namespace `TauCeti.SmoothMappingTorus`.

* `mfderiv_symm_iteratedFDeriv_apply_of_eventually`: the seam identity near a time `q` gives the
  seam identity for the jets of every order at `q`; `mfderiv_symm_iteratedFDeriv_apply_of_seam`
  and `mfderiv_symm_iteratedFDeriv_apply_of_isOpen` are its global and open-set forms.
* `forall_mfderiv_symm_apply_iff_forall_mfderiv_symm_iteratedFDeriv_apply`: on an open set, the
  seam identity is equivalent to the seam identity for the jets of every order.
* `mfderiv_symm_iteratedDeriv_apply_of_eventually`: the same for the derivatives in the time `t`
  alone.
* `mfderiv_inv_pow_apply_eq_of_seam`, `mfderiv_inv_pow_iteratedFDeriv_apply_of_seam`: a
  seam-compatible family, and with periodicity its jets, are compatible with every deck
  transformation.

## References

* Michael Hutchings and Michael Sullivan, *The periodic Floer homology of a Dehn twist*, Algebraic
  & Geometric Topology 5 (2005), 301–354, Section 2 (admissible almost complex structures on
  `ℝ × Y_φ`).
-/

public noncomputable section

open Filter
open scoped Manifold ContDiff Topology

namespace TauCeti.SmoothMappingTorus

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  (φ : M ≃ₘ⟮I, I⟯ M)

/-! ### Conjugation by differentials -/

section Conj

/-- The differential `dψ_x` of a diffeomorphism, as a continuous linear equivalence of the model
space. -/
private abbrev diffEquiv (ψ : M ≃ₘ⟮I, I⟯ M) (x : M) : E ≃L[ℝ] E :=
  ψ.mfderivToContinuousLinearEquiv (by simp) x

private theorem diffEquiv_apply (ψ : M ≃ₘ⟮I, I⟯ M) (x : M) (v : E) :
    diffEquiv ψ x v = mfderiv I I ψ x v :=
  ψ.mfderivToContinuousLinearEquiv_apply _ x v

/-- If `dψ_x ∘ B = B' ∘ dψ_x`, then `B'` is `B` conjugated by `dψ_x`. -/
private theorem eq_arrowCongr_of_mfderiv (ψ : M ≃ₘ⟮I, I⟯ M) {x : M} {B B' : E →L[ℝ] E}
    (h : ∀ v : TangentSpace I x, mfderiv I I ψ x (B v) = B' (mfderiv I I ψ x v)) :
    B' = (diffEquiv ψ x).arrowCongr (diffEquiv ψ x) B := by
  ext w
  obtain ⟨v, rfl⟩ := (diffEquiv ψ x).surjective w
  rw [ContinuousLinearEquiv.arrowCongr_apply, ContinuousLinearEquiv.symm_apply_apply,
    diffEquiv_apply, diffEquiv_apply]
  exact (h v).symm

/-- Conjugation by `dψ_x`, evaluated on the image of `dψ_x`. -/
private theorem arrowCongr_diffEquiv_apply (ψ : M ≃ₘ⟮I, I⟯ M) (x : M) (T : E →L[ℝ] E)
    (v : E) :
    (diffEquiv ψ x).arrowCongr (diffEquiv ψ x) T (mfderiv I I ψ x v) = mfderiv I I ψ x (T v) := by
  rw [← diffEquiv_apply, ContinuousLinearEquiv.arrowCongr_apply,
    ContinuousLinearEquiv.symm_apply_apply, diffEquiv_apply]

end Conj

/-! ### The seam identity for jets -/

section Seam

variable {A : ℝ × ℝ → M → E →L[ℝ] E} {φ}

/-- **The seam identity to every order.** If a family `A_(q, x)` of endomorphisms of the tangent
spaces of `M`, indexed by the time plane, satisfies the seam identity
`dφ⁻¹_x ∘ A_(q', x) = A_(q' + (0, 1), φ⁻¹ x) ∘ dφ⁻¹_x` for all times `q'` near `q`, its jets of
every order `k` in the time plane satisfy it at `q`:
`dφ⁻¹_x ∘ D^k A_(·, x)(q)(m) = D^k A_(·, φ⁻¹ x)(q + (0, 1))(m) ∘ dφ⁻¹_x`. -/
theorem mfderiv_symm_iteratedFDeriv_apply_of_eventually {q : ℝ × ℝ} {x : M}
    (h : ∀ᶠ q' in 𝓝 q, ∀ v : TangentSpace I x, mfderiv I I φ.symm x (A q' x v) =
      A (q' + (0, 1)) (φ.symm x) (mfderiv I I φ.symm x v))
    (k : ℕ) (m : Fin k → ℝ × ℝ) (v : TangentSpace I x) :
    mfderiv I I φ.symm x (iteratedFDeriv ℝ k (fun q' ↦ A q' x) q m v) =
      iteratedFDeriv ℝ k (fun q' ↦ A q' (φ.symm x)) (q + (0, 1)) m (mfderiv I I φ.symm x v) := by
  rw [ContinuousLinearEquiv.iteratedFDeriv_add_eq_of_eventually _ (f := fun q' ↦ A q' x)
    (g := fun q' ↦ A q' (φ.symm x))
    (h.mono fun q' hq' ↦ eq_arrowCongr_of_mfderiv φ.symm hq') k]
  exact (arrowCongr_diffEquiv_apply φ.symm x _ v).symm

/-- **The seam identity to every order, everywhere.** For a family satisfying the seam identity
at all points, the jets of every order satisfy it at all points. -/
theorem mfderiv_symm_iteratedFDeriv_apply_of_seam
    (ht : ∀ q x (v : TangentSpace I x),
      mfderiv I I φ.symm x (A q x v) = A (q + (0, 1)) (φ.symm x) (mfderiv I I φ.symm x v))
    (q : ℝ × ℝ) (x : M) (k : ℕ) (m : Fin k → ℝ × ℝ) (v : TangentSpace I x) :
    mfderiv I I φ.symm x (iteratedFDeriv ℝ k (fun q' ↦ A q' x) q m v) =
      iteratedFDeriv ℝ k (fun q' ↦ A q' (φ.symm x)) (q + (0, 1)) m (mfderiv I I φ.symm x v) :=
  mfderiv_symm_iteratedFDeriv_apply_of_eventually (Eventually.of_forall fun q' ↦ ht q' x) k m v

/-- If a family satisfies the seam identity on an open set `V ⊆ (ℝ × ℝ) × M`, the seam identity
for its jets of every order holds at every point of `V`. -/
theorem mfderiv_symm_iteratedFDeriv_apply_of_isOpen {V : Set ((ℝ × ℝ) × M)} (hV : IsOpen V)
    (ht : ∀ p ∈ V, ∀ v : TangentSpace I p.2, mfderiv I I φ.symm p.2 (A p.1 p.2 v) =
      A (p.1 + (0, 1)) (φ.symm p.2) (mfderiv I I φ.symm p.2 v))
    {q : ℝ × ℝ} {x : M} (hqx : (q, x) ∈ V) (k : ℕ) (m : Fin k → ℝ × ℝ) (v : TangentSpace I x) :
    mfderiv I I φ.symm x (iteratedFDeriv ℝ k (fun q' ↦ A q' x) q m v) =
      iteratedFDeriv ℝ k (fun q' ↦ A q' (φ.symm x)) (q + (0, 1)) m (mfderiv I I φ.symm x v) := by
  have hV' : IsOpen ((fun q' : ℝ × ℝ ↦ (q', x)) ⁻¹' V) := hV.preimage (by fun_prop)
  exact mfderiv_symm_iteratedFDeriv_apply_of_eventually
    (eventually_of_mem (hV'.mem_nhds hqx) fun q' hq' ↦ ht (q', x) hq') k m v

variable (φ) in
/-- On an open set `V ⊆ (ℝ × ℝ) × M`, a family satisfies the seam identity exactly when its jets
of every order satisfy it: the identity of order zero is the seam identity. -/
theorem forall_mfderiv_symm_apply_iff_forall_mfderiv_symm_iteratedFDeriv_apply
    {V : Set ((ℝ × ℝ) × M)} (hV : IsOpen V) :
    (∀ p ∈ V, ∀ v : TangentSpace I p.2, mfderiv I I φ.symm p.2 (A p.1 p.2 v) =
      A (p.1 + (0, 1)) (φ.symm p.2) (mfderiv I I φ.symm p.2 v)) ↔
    ∀ p ∈ V, ∀ (k : ℕ) (m : Fin k → ℝ × ℝ) (v : TangentSpace I p.2),
      mfderiv I I φ.symm p.2 (iteratedFDeriv ℝ k (fun q' ↦ A q' p.2) p.1 m v) =
        iteratedFDeriv ℝ k (fun q' ↦ A q' (φ.symm p.2)) (p.1 + (0, 1)) m
          (mfderiv I I φ.symm p.2 v) := by
  refine ⟨fun ht p hp k m v ↦ mfderiv_symm_iteratedFDeriv_apply_of_isOpen hV ht hp k m v,
    fun h p hp v ↦ ?_⟩
  simpa only [iteratedFDeriv_zero_apply] using h p hp 0 ![] v

/-- **The seam identity for the time derivatives.** If a family satisfies the seam identity at the
times `(s, t')` for `t'` near `t`, its derivatives of every order `k` in the time `t` alone satisfy
it at `(s, t)`. -/
theorem mfderiv_symm_iteratedDeriv_apply_of_eventually {s t : ℝ} {x : M}
    (h : ∀ᶠ t' in 𝓝 t, ∀ v : TangentSpace I x, mfderiv I I φ.symm x (A (s, t') x v) =
      A (s, t' + 1) (φ.symm x) (mfderiv I I φ.symm x v))
    (k : ℕ) (v : TangentSpace I x) :
    mfderiv I I φ.symm x (iteratedDeriv k (fun t' ↦ A (s, t') x) t v) =
      iteratedDeriv k (fun t' ↦ A (s, t') (φ.symm x)) (t + 1) (mfderiv I I φ.symm x v) := by
  have h' : ∀ᶠ t' in 𝓝 t, A (s, t' + 1) (φ.symm x) =
      (diffEquiv φ.symm x).arrowCongr (diffEquiv φ.symm x) (A (s, t') x) :=
    h.mono fun t' ht' ↦ eq_arrowCongr_of_mfderiv φ.symm ht'
  simp only [iteratedDeriv, ContinuousLinearEquiv.iteratedFDeriv_add_eq_of_eventually _
    (f := fun t' ↦ A (s, t') x) (g := fun t' ↦ A (s, t') (φ.symm x)) (c := 1) h' k,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    ContinuousLinearEquiv.coe_coe]
  exact (arrowCongr_diffEquiv_apply φ.symm x _ v).symm

end Seam

/-! ### All deck transformations -/

section Deck

variable {A : ℝ × ℝ → M → E →L[ℝ] E}
variable {φ}

/-- A seam-compatible family is compatible with every forward iterate of the seam: for every
`k ∈ ℕ`, `d(φ^(-k))_x ∘ A_(q, x) = A_(q + (0, k), φ^(-k) x) ∘ d(φ^(-k))_x`. -/
theorem mfderiv_inv_pow_apply_eq_of_seam
    (ht : ∀ q x (v : TangentSpace I x),
      mfderiv I I φ.symm x (A q x v) = A (q + (0, 1)) (φ.symm x) (mfderiv I I φ.symm x v))
    (k : ℕ) (q : ℝ × ℝ) (x : M) (v : TangentSpace I x) :
    mfderiv I I (⇑(φ⁻¹ ^ k)) x (A q x v) =
      A (q + (0, (k : ℝ))) ((φ⁻¹ ^ k) x) (mfderiv I I (⇑(φ⁻¹ ^ k)) x v) := by
  induction k generalizing q x v with
  | zero =>
    rw [pow_zero, Diffeomorph.coe_one, mfderiv_id]
    simp only [Nat.cast_zero, Prod.mk_zero_zero, add_zero, ContinuousLinearMap.id_apply]
    rfl
  | succ k ih =>
    have hcomp : mfderiv I I (⇑(φ⁻¹ ^ (k + 1))) x =
        (mfderiv I I φ.symm ((φ⁻¹ ^ k) x)).comp (mfderiv I I (⇑(φ⁻¹ ^ k)) x) := by
      rw [pow_succ', Diffeomorph.coe_mul, Diffeomorph.coe_inv]
      exact mfderiv_comp x (φ.symm.mdifferentiable (by simp) _)
        ((φ⁻¹ ^ k).mdifferentiable (by simp) x)
    have hx : (φ⁻¹ ^ (k + 1)) x = φ.symm ((φ⁻¹ ^ k) x) := by
      rw [pow_succ', Diffeomorph.mul_apply, Diffeomorph.inv_apply]
    have hq : q + (0, ((k + 1 : ℕ) : ℝ)) = q + (0, (k : ℝ)) + (0, 1) := by
      ext <;> simp [add_assoc]
    rw [hcomp, hx, hq]
    exact (congrArg (mfderiv I I φ.symm ((φ⁻¹ ^ k) x)) (ih q x v)).trans (ht _ _ _)

/-- **The jets along every seam.** For a family periodic in `s` and seam-compatible, the jets of
every order are compatible with every deck transformation
`((s, t), x) ↦ ((s + n, t + k), φ^(-k) x)`, `n ∈ ℤ`, `k ∈ ℕ`: the jet at `(q + (n, k), φ^(-k) x)`
is the jet at `(q, x)` conjugated by `d(φ^(-k))_x`. Exchanging the two points covers the deck
transformations with `k < 0`. -/
theorem mfderiv_inv_pow_iteratedFDeriv_apply_of_seam (hs : ∀ q x, A (q + (1, 0)) x = A q x)
    (ht : ∀ q x (v : TangentSpace I x),
      mfderiv I I φ.symm x (A q x v) = A (q + (0, 1)) (φ.symm x) (mfderiv I I φ.symm x v))
    (n : ℤ) (k : ℕ) (q : ℝ × ℝ) (x : M) (j : ℕ) (m : Fin j → ℝ × ℝ) (v : TangentSpace I x) :
    mfderiv I I (⇑(φ⁻¹ ^ k)) x (iteratedFDeriv ℝ j (fun q' ↦ A q' x) q m v) =
      iteratedFDeriv ℝ j (fun q' ↦ A q' ((φ⁻¹ ^ k) x)) (q + ((n : ℝ), (k : ℝ))) m
        (mfderiv I I (⇑(φ⁻¹ ^ k)) x v) := by
  have h : ∀ᶠ q' in 𝓝 q, A (q' + ((n : ℝ), (k : ℝ))) ((φ⁻¹ ^ k) x) =
      (diffEquiv (φ⁻¹ ^ k) x).arrowCongr (diffEquiv (φ⁻¹ ^ k) x) (A q' x) :=
    Eventually.of_forall fun q' ↦ by
      have hq : q' + ((n : ℝ), (k : ℝ)) = q' + (0, (k : ℝ)) + ((n : ℝ), 0) := by
        ext <;> simp [add_comm]
      have hper : Function.Periodic (fun q'' ↦ A q'' ((φ⁻¹ ^ k) x)) ((1 : ℝ), (0 : ℝ)) :=
        fun q'' ↦ hs q'' _
      rw [hq, show ((n : ℝ), (0 : ℝ)) = n • ((1 : ℝ), (0 : ℝ)) by ext <;> simp]
      rw [show A (q' + (0, (k : ℝ)) + n • ((1 : ℝ), (0 : ℝ))) ((φ⁻¹ ^ k) x) =
        A (q' + (0, (k : ℝ))) ((φ⁻¹ ^ k) x) from hper.zsmul n _]
      exact eq_arrowCongr_of_mfderiv (φ⁻¹ ^ k) (mfderiv_inv_pow_apply_eq_of_seam ht k q' x)
  rw [ContinuousLinearEquiv.iteratedFDeriv_add_eq_of_eventually _ (f := fun q' ↦ A q' x)
    (g := fun q' ↦ A q' ((φ⁻¹ ^ k) x)) h j]
  exact (arrowCongr_diffEquiv_apply (φ⁻¹ ^ k) x _ v).symm

end Deck

end TauCeti.SmoothMappingTorus
