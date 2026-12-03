/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Finite.CanonicalBilinear
public import TauCeti.LinearAlgebra.Matrix.Cartan.Realization.Basic
public import TauCeti.LinearAlgebra.Matrix.Cartan.Symmetrizable
public import TauCeti.LinearAlgebra.RootSystem.Affine.CartanMatrix

/-!
# The minimal realization and symmetrizability of `b.affineCartanMatrix`

For a base `b` of a finite crystallographic root pairing `P` with maximal-height root
`θ = b.highestRoot` (which is the highest root, making `b.affineCartanMatrix` the untwisted affine
Cartan matrix, when `P` is reduced and irreducible; see
`TauCeti/LinearAlgebra/RootSystem/Affine/CartanMatrix.lean`), `b.affineCartanMatrix` has entries
`⟨αₖ, αₗ^∨⟩` with `α₀ = -θ` at `none`. Since `TauCeti.SymmetrizableDatum` and
`TauCeti.CartanRealization` use the row convention `Aₖₗ = αₗ(hₖ)`, this file constructs for
`b.affineCartanMatrixᵀ`:

* over a characteristic-zero integral domain `R` (`[CommRing R] [IsDomain R] [CharZero R]`), the
  symmetrizability datum `RootPairing.Base.affineCartanSymmetrizableDatum` with symmetrizer
  `(P.posRootForm ℤ).rootLength (b.affineSimpleRootIndex k)`;
* over a characteristic-zero commutative ring `R`, the coroots `RootPairing.Base.affineCoroot` and
  roots `RootPairing.Base.affineRoot` on `N × R × R`;
* over a characteristic-zero field `K` (`[Field K] [CharZero K]`), the standard realization
  `RootPairing.Base.affineCartanRealization` on `N × K × K` (`𝔥 ⊕ K c ⊕ K d`), with central element
  `affineCentralElement` (`= (0, 1, 0)`) and null root `affineNullRoot` (`(h, a, t) ↦ t`).

When `P` is a root system over a characteristic-zero field `K`,
`cartanCenter_affineCartanRealization` shows the Cartan center is `K ∙ c`, so
`b.affineCartanRealization` is minimal (`isMinimal_affineCartanRealization`), and
`corootSpan_affineCartanRealization` identifies its coroot span with
`LinearMap.ker b.affineNullRoot` (the hyperplane `v.2.2 = 0`,
`mem_corootSpan_affineCartanRealization_iff`).

## References

* V. G. Kac, *Infinite-Dimensional Lie Algebras*, 3rd ed., §6.2.
-/

public section

open Matrix

namespace RootPairing.Base

section Symmetrizable

variable {ι R M N : Type*} [CommRing R] [IsDomain R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [Finite ι] [Nonempty ι]
  [P.IsCrystallographic] (b : P.Base)

/-- **Symmetrizability of `b.affineCartanMatrixᵀ`** (the untwisted affine Cartan matrix when `P` is
reduced and irreducible). Packaged in the row convention `cartan k l = αₗ(hₖ)` of
`TauCeti.SymmetrizableDatum`, the matrix is `b.affineCartanMatrixᵀ` and the symmetrizer is given by
the positive integer root lengths of Mathlib's canonical positive invariant form
`P.posRootForm ℤ`. -/
noncomputable def affineCartanSymmetrizableDatum :
    TauCeti.SymmetrizableDatum (Option b.support) :=
  letI : Fintype ι := Fintype.ofFinite ι
  { cartan := b.affineCartanMatrixᵀ
    diag k := by simp
    offDiag_nonpos k l hkl := b.affineCartanMatrix_le_zero_of_ne hkl.symm
    zero_comm k l := b.affineCartanMatrix_apply_eq_zero_iff_symm
    symmetrizer k := ((P.posRootForm ℤ).rootLength (b.affineSimpleRootIndex k)).toNat
    symmetrizer_pos k := by
      have hpos := (P.posRootForm ℤ).rootLength_pos (b.affineSimpleRootIndex k); omega
    symmetrizes k l := by
      have hk := ((P.posRootForm ℤ).rootLength_pos (b.affineSimpleRootIndex k)).le
      have hl := ((P.posRootForm ℤ).rootLength_pos (b.affineSimpleRootIndex l)).le
      rw [Int.toNat_of_nonneg hk, Int.toNat_of_nonneg hl, Matrix.transpose_apply,
        Matrix.transpose_apply, b.affineCartanMatrix_apply, b.affineCartanMatrix_apply, mul_comm,
        mul_comm ((P.posRootForm ℤ).rootLength _)]
      exact (P.posRootForm ℤ).pairingIn_mul_eq_pairingIn_mul_swap _ _ }

/-- The underlying generalized Cartan matrix of `affineCartanSymmetrizableDatum` is
`b.affineCartanMatrixᵀ`. -/
@[simp]
theorem affineCartanSymmetrizableDatum_cartan :
    b.affineCartanSymmetrizableDatum.cartan = b.affineCartanMatrixᵀ := (rfl)

/-- The symmetrizer of `affineCartanSymmetrizableDatum` is the root length of the corresponding
affine simple root under `P.posRootForm ℤ`. -/
@[simp]
theorem affineCartanSymmetrizableDatum_symmetrizer (k : Option b.support) :
    letI : Fintype ι := Fintype.ofFinite ι
    b.affineCartanSymmetrizableDatum.symmetrizer k =
      ((P.posRootForm ℤ).rootLength (b.affineSimpleRootIndex k)).toNat := (rfl)

end Symmetrizable

section CorootsAndRoots

variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [Finite ι] [Nonempty ι] (b : P.Base)

/-- The simple coroots in the standard realization `N × R × R`: `hᵢ = (αᵢ^∨, 0, 0)` for a
finite simple root `i` and `h₀ = (-θ^∨, 1, 0)` at the affine node. -/
noncomputable def affineCoroot : Option b.support → N × R × R
  | none => (-P.coroot b.highestRoot, 1, 0)
  | some i => (P.coroot i, 0, 0)

@[simp]
theorem affineCoroot_none :
    b.affineCoroot none = (-P.coroot b.highestRoot, 1, 0) := (rfl)

@[simp]
theorem affineCoroot_some (i : b.support) :
    b.affineCoroot (some i) = (P.coroot i, 0, 0) := (rfl)

/-- The simple roots in the standard realization `N × R × R`: `αᵢ(h, a, t) = ⟨αᵢ, h⟩` for a
finite simple root `i` and `α₀(h, a, t) = t - ⟨θ, h⟩` at the affine node. -/
noncomputable def affineRoot : Option b.support → Module.Dual R (N × R × R)
  | none => LinearMap.snd R R R ∘ₗ LinearMap.snd R N (R × R) -
      P.toLinearMap (P.root b.highestRoot) ∘ₗ LinearMap.fst R N (R × R)
  | some i => P.toLinearMap (P.root i) ∘ₗ LinearMap.fst R N (R × R)

@[simp]
theorem affineRoot_none (v : N × R × R) :
    b.affineRoot none v = v.2.2 - P.toLinearMap (P.root b.highestRoot) v.1 := (rfl)

@[simp]
theorem affineRoot_some (i : b.support) (v : N × R × R) :
    b.affineRoot (some i) v = P.toLinearMap (P.root i) v.1 := (rfl)

end CorootsAndRoots

section Realization

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M] [AddCommGroup N]
  [Module K N] {P : RootPairing ι K M N} [Finite ι] [Nonempty ι] (b : P.Base) [P.IsCrystallographic]

/-- **The standard realization of `b.affineCartanMatrixᵀ`** (the untwisted affine Cartan matrix
when `P` is reduced and irreducible) on `N × K × K`, representing `𝔥 ⊕ K c ⊕ K d`. -/
noncomputable def affineCartanRealization :
    TauCeti.CartanRealization (b.affineCartanMatrixᵀ.map (Int.cast : ℤ → K)) (N × K × K) where
  coroot := b.affineCoroot
  root := b.affineRoot
  coroot_linearIndependent := by
    rw [linearIndependent_option]
    refine ⟨b.linearIndepOn_coroot.map' (LinearMap.inl K N (K × K))
      (LinearMap.ker_eq_bot.mpr fun _ _ h ↦ (Prod.ext_iff.mp h).left), fun hmem ↦ ?_⟩
    let πc : N × K × K →ₗ[K] K := LinearMap.fst K K K ∘ₗ LinearMap.snd K N (K × K)
    have hker : Submodule.span K (Set.range (b.affineCoroot ∘ some)) ≤ LinearMap.ker πc :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; simp [πc, affineCoroot])
    simpa [πc, affineCoroot] using LinearMap.mem_ker.mp (hker hmem)
  root_linearIndependent := by
    rw [linearIndependent_option]
    refine ⟨?_, fun hmem ↦ ?_⟩
    · let emb : M →ₗ[K] Module.Dual K (N × K × K) :=
        (LinearMap.fst K N (K × K)).dualMap.comp P.toPerfPair.toLinearMap
      exact b.linearIndepOn_root.map' emb (LinearMap.ker_eq_bot.mpr fun _ _ hxy ↦
        P.toPerfPair.injective <| by ext h; simpa [emb] using LinearMap.congr_fun hxy (h, 0, 0))
    · let ev : Module.Dual K (N × K × K) →ₗ[K] K := Module.Dual.eval K (N × K × K) ((0 : N), 0, 1)
      have hker : Submodule.span K (Set.range (b.affineRoot ∘ some)) ≤ LinearMap.ker ev :=
        Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; simp [ev, affineRoot])
      simpa [ev, affineRoot] using LinearMap.mem_ker.mp (hker hmem)
  root_coroot k l := by
    rcases k with _ | i <;> rcases l with _ | j <;>
      simp [affineCoroot, affineRoot, RootPairing.root_coroot_eq_pairing,
        ← P.algebraMap_pairingIn ℤ]

@[simp]
theorem affineCartanRealization_coroot :
    b.affineCartanRealization.coroot = b.affineCoroot := (rfl)

@[simp]
theorem affineCartanRealization_root :
    b.affineCartanRealization.root = b.affineRoot := (rfl)

/-- The canonical central element `c = ∑ₖ aₖ^∨ hₖ` of `b.affineCartanRealization`. -/
noncomputable def affineCentralElement : N × K × K :=
  ∑ k : Option b.support, (b.affineComarks k : K) • b.affineCartanRealization.coroot k

/-- The defining sum formula `c = ∑ₖ aₖ^∨ hₖ` for `b.affineCentralElement`. -/
theorem affineCentralElement_def :
    b.affineCentralElement =
      ∑ k : Option b.support, (b.affineComarks k : K) • b.affineCartanRealization.coroot k := (rfl)

/-- **The canonical central element evaluates to `(0, 1, 0)`** in `N × K × K`. -/
@[simp]
theorem affineCentralElement_eq : b.affineCentralElement = (0, 1, 0) := by
  unfold affineCentralElement; rw [Fintype.sum_option]
  refine Prod.ext ?_ (Prod.ext (by simp [Prod.snd_sum]) (by simp [Prod.snd_sum]))
  simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sum, affineCartanRealization_coroot,
    affineCoroot_none, affineCoroot_some, affineComarks_none, Int.cast_one, one_smul,
    Int.cast_smul_eq_zsmul, ← b.coroot_highestRoot_eq_sum_affineComarks, neg_add_cancel]

/-- The central element belongs to the coroot span of `b.affineCartanRealization`. -/
theorem affineCentralElement_mem_corootSpan :
    b.affineCentralElement ∈ b.affineCartanRealization.corootSpan :=
  Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ _ (b.affineCartanRealization.coroot_mem_corootSpan k)

/-- The null root `δ = ∑ₖ aₖ αₖ` of `b.affineCartanRealization`. -/
noncomputable def affineNullRoot : Module.Dual K (N × K × K) :=
  ∑ k : Option b.support, (b.affineMarks k : K) • b.affineCartanRealization.root k

/-- The defining sum formula `δ = ∑ₖ aₖ αₖ` for `b.affineNullRoot`. -/
theorem affineNullRoot_def :
    b.affineNullRoot =
      ∑ k : Option b.support, (b.affineMarks k : K) • b.affineCartanRealization.root k := (rfl)

/-- **The null root evaluates to the degree coordinate**: `δ v = v.2.2`. -/
@[simp]
theorem affineNullRoot_apply (v : N × K × K) : b.affineNullRoot v = v.2.2 := by
  unfold affineNullRoot; rw [Fintype.sum_option]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply,
    affineMarks_none, Int.cast_one, one_smul, affineCartanRealization_root, affineRoot_none,
    affineRoot_some, smul_eq_mul]
  have hθ : P.toLinearMap (P.root b.highestRoot) v.1 =
      ∑ i : b.support, (b.affineMarks (some i) : K) * P.toLinearMap (P.root i) v.1 := by
    rw [b.root_highestRoot_eq_sum_affineMarks, map_sum, LinearMap.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul]
  rw [hθ]; ring

/-- **The coroot span of the standard affine realization is the kernel of the null root**,
provided `P` is a root system. -/
theorem corootSpan_affineCartanRealization [P.IsRootSystem] :
    b.affineCartanRealization.corootSpan = LinearMap.ker b.affineNullRoot := by
  refine le_antisymm ?_ fun v hv ↦ ?_
  · rw [TauCeti.CartanRealization.corootSpan_def, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rcases k with _ | i <;> simp [LinearMap.mem_ker]
  · rcases v with ⟨h, a, t⟩
    have ht : t = 0 := by simpa [LinearMap.mem_ker] using hv
    subst ht
    have hcoroot : (h, (0 : K), (0 : K)) ∈ b.affineCartanRealization.corootSpan := by
      have hrepr : ∑ i : b.support, b.toCoweightBasis.equivFun h i • P.coroot i = h := by
        simpa only [toCoweightBasis_apply] using b.toCoweightBasis.sum_equivFun h
      have hsum : (h, (0 : K), (0 : K)) =
          ∑ i : b.support,
            b.toCoweightBasis.equivFun h i • b.affineCartanRealization.coroot (some i) := by
        refine Prod.ext ?_ (Prod.ext (by simp [Prod.snd_sum]) (by simp [Prod.snd_sum]))
        simpa [Prod.fst_sum] using hrepr.symm
      rw [hsum]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (b.affineCartanRealization.coroot_mem_corootSpan (some i))
    have hcent : ((0 : N), a, (0 : K)) ∈ b.affineCartanRealization.corootSpan := by
      have ha : ((0 : N), a, (0 : K)) = a • b.affineCentralElement := by
        simp [affineCentralElement_eq]
      rw [ha]
      exact Submodule.smul_mem _ _ b.affineCentralElement_mem_corootSpan
    simpa using b.affineCartanRealization.corootSpan.add_mem hcoroot hcent

/-- **Membership in the coroot span of the standard affine realization** is vanishing of the degree
coordinate `v.2.2`, provided `P` is a root system. -/
theorem mem_corootSpan_affineCartanRealization_iff [P.IsRootSystem] (v : N × K × K) :
    v ∈ b.affineCartanRealization.corootSpan ↔ v.2.2 = 0 := by
  rw [b.corootSpan_affineCartanRealization, LinearMap.mem_ker, b.affineNullRoot_apply]

/-- **The Cartan center of the standard affine realization is the line spanned by `c`**,
provided `P` is a root system. -/
theorem cartanCenter_affineCartanRealization [P.IsRootSystem] :
    b.affineCartanRealization.cartanCenter = K ∙ b.affineCentralElement := by
  ext ⟨h, a, t⟩
  rw [TauCeti.CartanRealization.mem_cartanCenter_iff, Submodule.mem_span_singleton,
    b.affineCentralElement_eq]
  refine ⟨fun hzero ↦ ?_, fun ⟨c, hc⟩ k ↦ ?_⟩
  · have hh : h = 0 := P.flip.toPerfPair.injective <| by
      rw [map_zero]; exact b.toWeightBasis.ext fun i ↦ by simpa using hzero (some i)
    have ht : t = 0 := by simpa [hh] using hzero none
    exact ⟨a, by simp [hh, ht]⟩
  · have hfst : h = 0 := by simpa using (congrArg Prod.fst hc).symm
    have ht : t = 0 := by simpa using (congrArg (fun v ↦ v.snd.snd) hc).symm
    rcases k with _ | i <;> simp [hfst, ht]

/-- **The standard affine realization on `N × K × K` is minimal** for any finite crystallographic
root system over a field of characteristic zero. -/
theorem isMinimal_affineCartanRealization [P.IsRootSystem] :
    b.affineCartanRealization.IsMinimal := by
  rw [TauCeti.CartanRealization.isMinimal_iff_cartanCenter_le_corootSpan,
    b.cartanCenter_affineCartanRealization, Submodule.span_singleton_le_iff_mem]
  exact b.affineCentralElement_mem_corootSpan

end Realization

end RootPairing.Base
