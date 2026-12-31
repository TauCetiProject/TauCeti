/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Vanishing
public import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.TensorProduct.DirectLimitFG
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Torsion and the kernel of `M ⊗ N → M ⊗ P`

For an element `r` of a commutative semiring `R` and an `R`-module `M`, the right unitor
`M ⊗[R] R ≃ M` carries multiplication by `r` on the right factor to multiplication by `r` on `M`.
So the kernel of `(LinearMap.lsmul R R r).lTensor M` is the `r`-torsion `M[r]`
(`TauCeti.kerLTensorLsmulEquiv`). This identifies the cycles of the complex `M ⊗ R → M ⊗ R`,
which computes `Tor₁^R(M, R ⧸ (r))` when `r` is regular on `R`.

More generally, let `f : N → P` be an injective linear map of modules over a principal ideal domain.
If `r • m = 0` and `f n = r • p`, then `m ⊗ f n = r • m ⊗ p = 0`. These evident elements `m ⊗ n`,
with `r ≠ 0`, span the kernel of `M ⊗ N → M ⊗ P` (`TauCeti.ker_lTensor_eq_span_of_injective`). When
`P` is projective that kernel is `Tor₁^R(M, P ⧸ N)`, and the elements are those of Mac Lane's
presentation of the torsion product. The proof writes an element of the kernel as a finite sum
`∑ᵢ mᵢ ⊗ nᵢ` for which `∑ᵢ mᵢ ⊗ f nᵢ` vanishes for the trivial reason
(`TauCeti.lTensor_eq_zero_iff_exists_vanishesTrivially`, over any commutative ring), and
diagonalises the resulting finite system of relations by the Smith normal form.

## References

* S. Mac Lane, *Homology*, Grundlehren der mathematischen Wissenschaften 114, Springer (1963),
  Chapter V, Section 6 (generators of the torsion product).
-/

public section

open Submodule TensorProduct

namespace TauCeti

section Lsmul

variable {R : Type*} [CommSemiring R] (M : Type*) [AddCommMonoid M] [Module R M] (r : R)

/-- The right unitor `M ⊗[R] R ≃ M` intertwines `(LinearMap.lsmul R R r).lTensor M` with
multiplication by `r` on `M`. -/
theorem lTensor_lsmul_comp_rid_symm :
    (LinearMap.lsmul R R r).lTensor M ∘ₗ (TensorProduct.rid R M).symm.toLinearMap =
      (TensorProduct.rid R M).symm.toLinearMap ∘ₗ LinearMap.lsmul R M r :=
  LinearMap.ext fun x => by simpa using tmul_smul (R := R) r x (1 : R)

/-- The kernel of `x ⊗ s ↦ x ⊗ r s` on `M ⊗[R] R` is the `r`-torsion `M[r]` of `M`, through the
right unitor `M ⊗[R] R ≃ M`. -/
noncomputable def kerLTensorLsmulEquiv :
    LinearMap.ker ((LinearMap.lsmul R R r).lTensor M) ≃ₗ[R] torsionBy R M r :=
  (TensorProduct.rid R M).ofSubmodules _ _ <| by
    rw [map_equiv_eq_comap_symm, ← LinearMap.ker_comp, lTensor_lsmul_comp_rid_symm,
      LinearEquiv.ker_comp, torsionBy_eq_ker_lsmul]

@[simp]
theorem coe_kerLTensorLsmulEquiv_apply (x : LinearMap.ker ((LinearMap.lsmul R R r).lTensor M)) :
    (kerLTensorLsmulEquiv M r x : M) = TensorProduct.rid R M x :=
  LinearEquiv.ofSubmodules_apply _ _ x

@[simp]
theorem coe_kerLTensorLsmulEquiv_symm_apply (x : torsionBy R M r) :
    ((kerLTensorLsmulEquiv M r).symm x : M ⊗[R] R) = (x : M) ⊗ₜ 1 :=
  (LinearEquiv.ofSubmodules_symm_apply _ _ x).trans (TensorProduct.rid_symm_apply _)

end Lsmul

section Kernel

variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] {f : N →ₗ[R] P}

/-- An element of `M ⊗[R] N` dies in `M ⊗[R] P` exactly when it can be written as a finite sum
`∑ᵢ mᵢ ⊗ nᵢ` such that `∑ᵢ mᵢ ⊗ f nᵢ` vanishes trivially, that is, by finitely many linear relations
between the `mᵢ`. In Mathlib's `TensorProduct.vanishesTrivially_iff_sum_tmul_eq_zero` the `mᵢ` have
to generate `M`; here `M` is arbitrary and the expression is chosen. -/
theorem lTensor_eq_zero_iff_exists_vanishesTrivially {z : M ⊗[R] N} :
    f.lTensor M z = 0 ↔ ∃ (l : ℕ) (m : Fin l → M) (n : Fin l → N),
      z = ∑ i, m i ⊗ₜ n i ∧ VanishesTrivially R m (f ∘ n) := by
  refine ⟨fun hz ↦ ?_, ?_⟩
  · obtain ⟨M₁, hM₁, z₁, rfl⟩ := TensorProduct.exists_of_fg z
    have h₁ : (M₁.subtype).rTensor P (f.lTensor M₁ z₁) = 0 := by
      rwa [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
        ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply]
    obtain ⟨M₂, h, hM₂, h₂⟩ := TensorProduct.eq_zero_of_fg_of_subtype_eq_zero hM₁ h₁
    have : Module.Finite R M₂ := Module.Finite.iff_fg.2 hM₂
    obtain ⟨l, m, hm⟩ := Module.Finite.exists_fin (R := R) (M := M₂)
    obtain ⟨n, hn⟩ := exists_eq_sum_tmul_of_span_eq_top hm
      (TensorProduct.comm R M₂ N ((inclusion h).rTensor N z₁))
    replace hn : (inclusion h).rTensor N z₁ = ∑ i, m i ⊗ₜ n i :=
      (TensorProduct.comm R M₂ N).injective (hn.trans (by simp))
    obtain ⟨k, a, y, hy, ha⟩ : VanishesTrivially R m (f ∘ n) :=
      vanishesTrivially_of_sum_tmul_eq_zero R hm <| by
        rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
          ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, hn] at h₂
        simpa using h₂
    refine ⟨l, fun i ↦ m i, n, ?_, k, a, y, hy, fun j ↦ by simpa using congrArg M₂.subtype (ha j)⟩
    rw [← subtype_comp_inclusion M₁ M₂ h, LinearMap.rTensor_comp_apply, hn]
    simp
  · rintro ⟨l, m, n, rfl, h⟩
    simpa using sum_tmul_eq_zero_of_vanishesTrivially R h

/-- **The kernel of `M ⊗ N → M ⊗ P` over a principal ideal domain**, for an injective map
`f : N → P`: it is spanned by the pure tensors `m ⊗ n` for which there are `r ≠ 0` and `p` with
`r • m = 0` and `f n = r • p`. -/
theorem ker_lTensor_eq_span_of_injective [IsDomain R] [IsPrincipalIdealRing R]
    (hf : Function.Injective f) :
    LinearMap.ker (f.lTensor M) = span R {t | ∃ (r : R) (m : M) (n : N) (p : P),
      r ≠ 0 ∧ r • m = 0 ∧ f n = r • p ∧ m ⊗ₜ[R] n = t} := by
  refine le_antisymm (fun z hz ↦ ?_) (span_le.2 ?_)
  · obtain ⟨d, m, n, rfl, k, a, y, hy, ha⟩ := lTensor_eq_zero_iff_exists_vanishesTrivially.1 hz
    let q : (Fin k → R) →ₗ[R] P := Fintype.linearCombination R y
    have hq (i : Fin d) : q (a i) = f (n i) := (hy i).symm
    let K := (LinearMap.range f).comap q
    let g : K →ₗ[R] N :=
      (LinearEquiv.ofInjective f hf).symm.toLinearMap ∘ₗ q.restrict fun _ h ↦ h
    have hg (v : K) : f (g v) = q v :=
      congrArg Subtype.val ((LinearEquiv.ofInjective f hf).apply_symm_apply _)
    obtain ⟨l, B⟩ := K.smithNormalForm (Pi.basisFun R (Fin k))
    let v (i : Fin d) : K := ⟨a i, n i, (hq i).symm⟩
    obtain ⟨c, hc⟩ := eq_repr_basis_right B.bN (∑ i, m i ⊗ₜ[R] v i)
    rw [Finsupp.sum_fintype _ _ (by simp)] at hc
    have hac (i : Fin l) : B.a i • c i = 0 := by
      have h₀ : ∑ i, m i ⊗ₜ[R] a i = 0 := sum_tmul_eq_zero_of_vanishesTrivially R
        ⟨k, a, fun j ↦ Pi.single j 1, fun i ↦ pi_eq_sum_univ' (a i), ha⟩
      have h := congrArg (fun w ↦ equivFinsuppOfBasisRight B.bM (K.subtype.lTensor M w) (B.f i)) hc
      simpa [v, h₀, B.snf, equivFinsuppOfBasisRight_apply_tmul_apply, Finsupp.single_apply,
        B.f.injective.eq_iff] using h
    have hz' : ∑ i, m i ⊗ₜ[R] n i = ∑ i, c i ⊗ₜ g (B.bN i) := by
      have := congrArg (g.lTensor M) hc
      simp only [map_sum, LinearMap.lTensor_tmul] at this
      rw [this]
      exact Finset.sum_congr rfl fun i _ ↦ congrArg _ (hf ((hg _).trans (hq i))).symm
    rw [hz']
    refine sum_mem fun i _ ↦ subset_span ⟨B.a i, c i, g (B.bN i), q (B.bM (B.f i)), fun h ↦ ?_,
      hac i, ?_, rfl⟩
    · exact B.bN.ne_zero i (Subtype.ext (by rw [B.snf, h, zero_smul]; rfl))
    · rw [hg, B.snf, map_smul]
  · rintro _ ⟨r, m, n, p, -, hm, hn, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.lTensor_tmul, hn, ← smul_tmul, hm, zero_tmul]

end Kernel

end TauCeti
