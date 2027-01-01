/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Hermitian
import TauCeti.RepresentationTheory.Compact.Unitarizable

/-!
# The unitarian trick for matrix groups

A compact group acting on `𝕜ⁿ` through a continuous homomorphism `f : G → GL n 𝕜` preserves a
positive-definite Hermitian form. `ContRepresentation.isUnitarizable` gives this form as a
positive-definite operator on a Hilbert space; here it is a positive-definite matrix `M` with
`(f g)ᴴ * M * f g = M` for all `g`.

## Main results

* `MonoidHom.exists_posDef_conjTranspose_mul_mul_eq`: the invariant positive-definite matrix.

## References

* D. Bump, *Lie Groups*, second edition, Chapter 2.
-/

public section

open Matrix
open scoped ComplexOrder

/-- **The unitarian trick for matrices.** The image of a compact group under a continuous
homomorphism to `GL n 𝕜` preserves a positive-definite Hermitian form: there is a positive-definite
matrix `M` with `(f g)ᴴ * M * f g = M` for every `g`. The operations of `G` need not be continuous,
because only the image of `G` matters. -/
theorem MonoidHom.exists_posDef_conjTranspose_mul_mul_eq {𝕜 G n : Type*} [RCLike 𝕜] [Group G]
    [TopologicalSpace G] [CompactSpace G] [Fintype n] [DecidableEq n]
    (f : G →* GL n 𝕜) (hf : Continuous f) :
    ∃ M : Matrix n n 𝕜, M.PosDef ∧ ∀ g, (f g).valᴴ * M * (f g).val = M := by
  let T := toEuclideanCLM (n := n) (𝕜 := 𝕜)
  have : CompactSpace f.range := isCompact_iff_compactSpace.1 (isCompact_range hf)
  let π : ContRepresentation 𝕜 f.range (EuclideanSpace 𝕜 n) :=
    .ofMonoidHom ((T : Matrix n n 𝕜 →* _).comp ((Units.coeHom _).comp f.range.subtype))
  have hT : Continuous T := LinearMap.continuous_of_finiteDimensional T.toLinearEquiv.toLinearMap
  have hπ : Continuous π := hT.comp (Units.continuous_val.comp continuous_subtypeVal)
  obtain ⟨S, hS, hpos, hinv⟩ := π.isUnitarizable hπ
  refine ⟨T.symm S, ?_, fun g ↦ T.injective ?_⟩
  · have hTS : T (T.symm S) = S := T.apply_symm_apply S
    have hherm : (T.symm S).IsHermitian := by
      rw [isHermitian_iff_isSelfAdjoint]
      exact hS.map T.symm
    refine .of_dotProduct_mulVec_pos hherm fun x hx ↦ RCLike.pos_iff.2 ⟨?_, ?_⟩
    · have h := hpos (WithLp.toLp 2 x) (by simpa using hx)
      rw [← hTS, toEuclideanCLM_toLp, ← inner_conj_symm, RCLike.conj_re] at h
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using h
    · exact hherm.im_star_dotProduct_mulVec_self x
  · refine (map_mul T _ _).trans ?_
    rw [map_mul T, ← star_eq_conjTranspose, map_star T, mul_assoc]
    exact (congrArg (fun A ↦ star (T (f g).val) * (A * T (f g).val))
      (T.apply_symm_apply S)).trans ((hinv ⟨f g, g, rfl⟩).trans (T.apply_symm_apply S).symm)
