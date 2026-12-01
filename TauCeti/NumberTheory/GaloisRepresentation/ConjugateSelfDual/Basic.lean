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
complex conjugation), `K` a topological commutative semiring, `χ : G →* K` a character and `t ∈ ℕ`.
A representation `R : G →* Mat_n(K)` is **conjugate self-dual with twist `t`** if it is continuous,
the trace form `(X, Y) ↦ tr (X Y)` (`TauCeti.traceBilinForm`) is nondegenerate on the `K`-span of
`R(G)`, and `tr R(g^c) = χ(g)^(t - 1) * tr R(g⁻¹)` for all `g`, where `t - 1` is read as `0` when
`t = 0` (natural subtraction).

## Main definitions

* `TauCeti.ConjSelfDual.IsConjSelfDual`: conjugate self-duality with twist `t`.
* `Matrix.diagonalRep`: the diagonal representation `⊕_{e < t} χ ^ e`.

## Main results

* `TauCeti.traceBilinForm_restrict_range_diagonalLinearMap_nondegenerate`: the trace form is
  nondegenerate on the subspace of diagonal matrices over any commutative semiring.
* `Matrix.span_range_diagonalRep`: if the powers `χ ^ e` for `e < t` are pairwise distinct over a
  field, then the image of `⊕_{e < t} χ ^ e` spans all diagonal matrices.
* `Matrix.span_range_diagonalRep_comp`: spanning all diagonal matrices transfers along any ring
  homomorphism `ι : L →+* K`.
* `TauCeti.ConjSelfDual.isConjSelfDual_diagonalRep`: if `χ` is continuous, `χ(g^c) = χ(g)` and the
  powers `χ ^ e` for `e < t` are pairwise distinct, then `⊕_{e < t} χ ^ e` is conjugate
  self-dual with twist `t`.
-/

public section

noncomputable section

namespace TauCeti

/-- The trace form `TauCeti.traceBilinForm` is nondegenerate when restricted to the subspace of
diagonal matrices over any commutative semiring. -/
theorem traceBilinForm_restrict_range_diagonalLinearMap_nondegenerate
    (R : Type*) (n : Type*) [CommSemiring R] [Fintype n] [DecidableEq n] :
    ((traceBilinForm R n).restrict
      (LinearMap.range (Matrix.diagonalLinearMap n R R))).Nondegenerate := by
  have hsymm := (traceBilinForm_isSymm R n).restrict
    (LinearMap.range (Matrix.diagonalLinearMap n R R))
  have hleft : ((traceBilinForm R n).restrict
      (LinearMap.range (Matrix.diagonalLinearMap n R R))).SeparatingLeft := by
    rintro ⟨_, ⟨x, rfl⟩⟩ hx
    refine Subtype.ext ?_
    ext i j
    by_cases hij : i = j
    · subst hij
      have h := hx ⟨Matrix.diagonal (Pi.single i 1), ⟨Pi.single i 1, rfl⟩⟩
      simpa [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply, traceBilinForm_apply,
        Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Pi.single_apply, mul_ite] using h
    · simp [hij]
  exact ⟨hleft, fun y hy => hleft y fun x => hsymm.eq y x ▸ hy x⟩

end TauCeti

namespace Matrix

variable {G K L : Type*} {t : ℕ}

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
  have hcomp : (Matrix.diagonalLinearMap (Fin t) K K ∘ v) = diagonalRep χ t := by
    funext g
    simp [hv, diagonalRep_apply]
  have hmap : Submodule.map (Matrix.diagonalLinearMap (Fin t) K K)
      (Submodule.span K (Set.range v)) = Submodule.span K (Set.range (diagonalRep χ t)) := by
    rw [Submodule.map_span, ← Set.range_comp, hcomp]
  rw [← hmap, htop, Submodule.map_top]

/-- If the images of `diagonalRep χ t` span all diagonal matrices over `L`, then after
post-composing `χ` with any ring homomorphism `ι : L →+* K`, the images of
`diagonalRep (ι.toMonoidHom.comp χ) t` span all diagonal matrices over `K`. -/
theorem span_range_diagonalRep_comp [Monoid G] [CommSemiring L] [CommSemiring K]
    (χ : G →* L) (ι : L →+* K)
    (hspan : Submodule.span L (Set.range (diagonalRep χ t)) =
      LinearMap.range (Matrix.diagonalLinearMap (Fin t) L L)) :
    Submodule.span K (Set.range (diagonalRep (ι.toMonoidHom.comp χ) t)) =
      LinearMap.range (Matrix.diagonalLinearMap (Fin t) K K) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    exact ⟨fun e => ι (χ g) ^ (e : ℕ), by simp [diagonalRep_apply]⟩
  · rintro _ ⟨x, rfl⟩
    have hdecomp : Matrix.diagonalLinearMap (Fin t) K K x =
        ∑ i : Fin t, x i • Matrix.diagonal (Pi.single i (1 : K)) := by
      ext r s
      simp [Matrix.sum_apply, Matrix.diagonal_apply, Pi.single_apply]
    rw [hdecomp]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    have hmem : Matrix.diagonal (Pi.single i (1 : L)) ∈
        Submodule.span L (Set.range (diagonalRep χ t)) :=
      hspan ▸ ⟨Pi.single i (1 : L), rfl⟩
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
    have heq : ∑ g ∈ c.support, ι (c g) • diagonalRep (ι.toMonoidHom.comp χ) t g =
        Matrix.diagonal (Pi.single i (1 : K)) := by
      ext r s
      have hrs := congrArg (fun M : Matrix (Fin t) (Fin t) L => ι (M r s)) hc
      simpa [Finsupp.sum, Matrix.sum_apply, diagonalRep_apply,
        Matrix.diagonal_apply, Pi.single_apply, map_sum, map_mul, map_pow, apply_ite]
        using hrs
    rw [← heq]
    exact Submodule.sum_mem _ fun g _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)

end Matrix

namespace TauCeti.ConjSelfDual

variable {G K : Type*} {n t : ℕ}

/-- A representation `R : G →* Mat_n(K)` is **conjugate self-dual with twist `t`** (relative to
the automorphism `c` and the character `χ`) if it is continuous, the trace form
`TauCeti.traceBilinForm` is nondegenerate on the span of its image, and
`tr R(g^c) = χ(g)^(t - 1) * tr R(g⁻¹)`. -/
structure IsConjSelfDual [Group G] [CommSemiring K] [TopologicalSpace G] [TopologicalSpace K]
    (c : G ≃* G) (χ : G →* K) (t : ℕ) (R : G →* Matrix (Fin n) (Fin n) K) : Prop where
  /-- The matrix representation `R` is continuous. -/
  continuous : Continuous R
  /-- The trace form `TauCeti.traceBilinForm` is nondegenerate on the `K`-span of `R(G)`. -/
  nondegenerate : ((TauCeti.traceBilinForm K (Fin n)).restrict
    (Submodule.span K (Set.range R))).Nondegenerate
  /-- Twisted conjugate self-duality on traces: `tr R(g^c) = χ(g)^(t - 1) * tr R(g⁻¹)`. -/
  trace_conj : ∀ g, (R (c g)).trace = χ g ^ (t - 1) * (R g⁻¹).trace

/-- The direct sum of the first `t` powers of a continuous, conjugation-invariant character
is conjugate self-dual when those powers are distinct. -/
theorem isConjSelfDual_diagonalRep [Group G] [Field K]
    [TopologicalSpace G] [TopologicalSpace K] [ContinuousMul K]
    (c : G ≃* G) (χ : G →* K)
    (hcont : Continuous χ) (hc : ∀ g, χ (c g) = χ g)
    (hχ : Function.Injective fun e : Fin t => χ ^ (e : ℕ)) :
    IsConjSelfDual c χ t (Matrix.diagonalRep χ t) where
  continuous := Continuous.matrix_diagonal (continuous_pi fun e => hcont.pow _)
  nondegenerate := by
    rw [Matrix.span_range_diagonalRep χ hχ]
    exact TauCeti.traceBilinForm_restrict_range_diagonalLinearMap_nondegenerate K (Fin t)
  trace_conj g := by
    have hmul : χ g * χ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    simp only [Matrix.trace_diagonalRep, hc, Finset.mul_sum]
    rw [← Equiv.sum_comp Fin.revPerm fun e : Fin t => χ g ^ (e : ℕ)]
    refine Finset.sum_congr rfl fun e _ => ?_
    have he : (t - 1) = ((Fin.revPerm e : Fin t) : ℕ) + (e : ℕ) := by
      simp only [Fin.revPerm_apply, Fin.val_rev]
      have := e.isLt
      omega
    rw [he, pow_add, mul_assoc, ← mul_pow, hmul, one_pow, mul_one]

end TauCeti.ConjSelfDual
