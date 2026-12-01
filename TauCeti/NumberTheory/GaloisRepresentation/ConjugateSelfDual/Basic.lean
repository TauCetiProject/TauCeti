/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.TraceForm
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Conjugate self-dual representations with a twist

Let `G` be a topological group with an automorphism `c` (the conjugation `g ↦ g^c` by a lift of
complex conjugation), `K` a topological field, `χ : G →* K` a character and `t ∈ ℕ`. A
representation `R : G →* Mat_n(K)` is **conjugate self-dual with twist `t`** if it is continuous,
the trace form `(X, Y) ↦ tr (X Y)` (`TauCeti.traceBilinForm`) is nondegenerate on the `K`-span of
`R(G)`, and `tr R(g^c) = χ(g)^(t - 1) * tr R(g⁻¹)` for all `g`, where `t - 1` is read as `0` when
`t = 0` (natural subtraction).

## Main definitions

* `TauCeti.ConjSelfDual.IsConjSelfDual`: conjugate self-duality with twist `t`.
* `TauCeti.ConjSelfDual.diagonalRep`: the diagonal representation `⊕_{e < t} χ ^ e`.

## Main results

* `TauCeti.ConjSelfDual.span_range_diagonalRep`: if the powers `χ ^ e` for `e < t` are pairwise
  distinct, then the image of `⊕_{e < t} χ ^ e` spans all diagonal matrices.
* `TauCeti.ConjSelfDual.isConjSelfDual_diagonalRep`: if `χ` is continuous, `χ(g^c) = χ(g)` and the
  powers `χ ^ e` for `e < t` are pairwise distinct, then `⊕_{e < t} χ ^ e` is conjugate
  self-dual with twist `t`.
-/

public section

noncomputable section

namespace TauCeti.ConjSelfDual

variable {G K : Type*} {n : ℕ}

section IsConjSelfDual

variable [Group G] [CommSemiring K] [TopologicalSpace G] [TopologicalSpace K]

/-- A representation `R : G →* Mat_n(K)` is **conjugate self-dual with twist `t`** (relative to
the automorphism `c` and the character `χ`) if it is continuous, the trace form
`TauCeti.traceBilinForm` is nondegenerate on the span of its image, and
`tr R(g^c) = χ(g)^(t - 1) * tr R(g⁻¹)`. -/
@[expose] def IsConjSelfDual (c : G ≃* G) (χ : G →* K) (t : ℕ)
    (R : G →* Matrix (Fin n) (Fin n) K) : Prop :=
  Continuous R ∧
    ((TauCeti.traceBilinForm K (Fin n)).restrict
      (Submodule.span K (Set.range R))).Nondegenerate ∧
    ∀ g, (R (c g)).trace = χ g ^ (t - 1) * (R g⁻¹).trace

end IsConjSelfDual

section Diagonal

variable {t : ℕ}

section

variable [Monoid G] [CommSemiring K]

/-- The representation `⊕_{e < t} χ ^ e`, as a homomorphism to diagonal matrices. -/
def diagonalRep (χ : G →* K) (t : ℕ) : G →* Matrix (Fin t) (Fin t) K where
  toFun g := Matrix.diagonal fun e : Fin t => χ g ^ (e : ℕ)
  map_one' := by simp
  map_mul' g h := by simp [Matrix.diagonal_mul_diagonal, mul_pow]

@[simp]
theorem diagonalRep_apply (χ : G →* K) (g : G) :
    diagonalRep χ t g = Matrix.diagonal fun e : Fin t => χ g ^ (e : ℕ) :=
  (rfl)

theorem trace_diagonalRep (χ : G →* K) (g : G) :
    (diagonalRep χ t g).trace = ∑ e : Fin t, χ g ^ (e : ℕ) := by
  simp [diagonalRep_apply, Matrix.trace_diagonal]

end

/-- If the powers `χ ^ e`, `e < t`, are pairwise distinct, then the images of `⊕ χ ^ e` span
all diagonal matrices. -/
theorem span_range_diagonalRep [Monoid G] [Field K] (χ : G →* K)
    (hχ : Function.Injective fun e : Fin t => χ ^ (e : ℕ)) :
    Submodule.span K (Set.range (diagonalRep χ t)) =
      LinearMap.range (Matrix.diagonalLinearMap (Fin t) K K) := by
  set v : G → (Fin t → K) := fun g e => χ g ^ (e : ℕ) with hv
  have hli : LinearIndependent K fun e : Fin t => ((χ ^ (e : ℕ) : G →* K) : G → K) :=
    (linearIndependent_monoidHom G K).comp _ hχ
  have htop : Submodule.span K (Set.range v) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hfmap⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne) inferInstance
    refine hf0 (LinearMap.pi_ext' fun e => LinearMap.ext_ring ?_)
    have hsum : ∑ e : Fin t, f (Pi.single e 1) • ((χ ^ (e : ℕ) : G →* K) : G → K) = 0 := by
      funext g
      have hg : f (v g) = 0 := by
        have : f (v g) ∈ (Submodule.span K (Set.range v)).map f :=
          Submodule.mem_map_of_mem (Submodule.subset_span ⟨g, rfl⟩)
        simpa [hfmap] using this
      have hvg : v g = ∑ e : Fin t, χ g ^ (e : ℕ) • (Pi.single e 1 : Fin t → K) := by
        funext e
        simp [hv, Finset.sum_apply, Pi.single_apply]
      rw [hvg, map_sum] at hg
      simpa [Finset.sum_apply, mul_comm] using hg
    have := Fintype.linearIndependent_iff.1 hli _ hsum
    simpa using this _
  have hmap : Submodule.map (Matrix.diagonalLinearMap (Fin t) K K) (Submodule.span K (Set.range v))
      = Submodule.span K (Set.range (diagonalRep χ t)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [← hmap, htop, Submodule.map_top]

/-- The direct sum of the first `t` powers of a continuous, conjugation-invariant character
is conjugate self-dual when those powers are distinct. -/
theorem isConjSelfDual_diagonalRep [Group G] [Field K]
    [TopologicalSpace G] [TopologicalSpace K] [ContinuousMul K]
    (c : G ≃* G) (χ : G →* K)
    (hcont : Continuous χ) (hc : ∀ g, χ (c g) = χ g)
    (hχ : Function.Injective fun e : Fin t => χ ^ (e : ℕ)) :
    IsConjSelfDual c χ t (diagonalRep χ t) := by
  refine ⟨?_, ?_, ?_⟩
  · exact Continuous.matrix_diagonal (continuous_pi fun e => hcont.pow _)
  · rw [span_range_diagonalRep χ hχ]
    set D := LinearMap.range (Matrix.diagonalLinearMap (Fin t) K K)
    have key : ∀ X ∈ D, (∀ Y ∈ D, (X * Y).trace = 0) → X = 0 := by
      rintro X ⟨x, rfl⟩ h
      funext i j
      by_cases hij : i = j
      · subst hij
        simpa [Matrix.trace_diagonal, Pi.single_apply, mul_ite] using
          h (Matrix.diagonal (Pi.single i 1)) ⟨_, rfl⟩
      · simp [hij]
    refine ⟨fun x hx => Subtype.ext (key x x.property fun Y hY => ?_),
      fun y hy => Subtype.ext (key y y.property fun Y hY => ?_)⟩
    · have h := hx ⟨Y, hY⟩
      rw [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
        TauCeti.traceBilinForm_apply] at h
      exact h
    · have h := hy ⟨Y, hY⟩
      rw [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
        TauCeti.traceBilinForm_apply, Matrix.trace_mul_comm] at h
      exact h
  · intro g
    have hmul : χ g * χ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    simp only [trace_diagonalRep, hc, Finset.mul_sum]
    rw [← Equiv.sum_comp Fin.revPerm fun e : Fin t => χ g ^ (e : ℕ)]
    refine Finset.sum_congr rfl fun e _ => ?_
    have he : (t - 1) = ((Fin.revPerm e : Fin t) : ℕ) + (e : ℕ) := by
      simp [Fin.revPerm]
      have := e.isLt
      omega
    rw [he, pow_add, mul_assoc, ← mul_pow, hmul, one_pow, mul_one]

end Diagonal

end TauCeti.ConjSelfDual
