/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.Reductive.Basic
public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Basic
public import TauCeti.LinearAlgebra.Eigenspace.Nonneg
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Basic.Real.Basic
import TauCeti.Algebra.Lie.AdjointAction.Basic
import TauCeti.Algebra.Lie.CartanInvolution.Spectral

/-!
# The restricted root space decomposition

Let `θ` be a Cartan involution of a real Lie algebra `𝔤₀` and `𝔞` an abelian subspace of the
`-1`-eigenspace `𝔭` of `θ`. The operators `ad H`, `H ∈ 𝔞`, commute, and each is self-adjoint for
the positive definite twisted Killing form `B_θ(x, y) = -B(x, θ y)`, hence diagonalizable over `ℝ`.
So they are simultaneously diagonalizable, and `𝔤₀` is the internal direct sum of the restricted
root spaces `𝔤_λ`, `λ ∈ 𝔞*`:

`𝔤₀ = 𝔤_0 ⊕ ⨁_{λ ∈ Σ} 𝔤_λ`.

This is the direct route of Knapp's construction, which needs no group: only the joint eigenspaces
of `ad 𝔞` for linear eigenvalue functions are nonzero, since `ad` is linear.

Whenever the restricted root spaces of a submodule `𝔞` span the Lie algebra, the eigenspaces of each
single `ad H`, `H ∈ 𝔞`, are sums of restricted root spaces: the eigenspace of eigenvalue `c` is the
sum of the `𝔤_λ` with `λ(H) = c`.

## Main results

* `Submodule.eigenspace_ad_eq_iSup_restrictedRootSpace`: if the restricted root spaces span `𝔤₀`,
  the eigenspace of `ad H`, `H ∈ 𝔞`, of eigenvalue `c` is the sum of the `𝔤_λ` with `λ(H) = c`;
  `Submodule.ker_ad_eq_iSup_restrictedRootSpace` and
  `Submodule.nonnegEigenspaces_ad_eq_iSup_restrictedRootSpace` are the forms for the centralizer
  of `H` and for the sum of the eigenspaces with nonnegative eigenvalue.
* `Submodule.iSup_restrictedRootSpace_eq_top_of_iSup_eigenspace_eq_top`: the restricted root spaces
  of an abelian subspace whose elements have diagonalizable `ad` span the Lie algebra.
* `Submodule.iSup_inf_restrictedRootSpace_of_iSup_eq_top`: if the restricted root spaces span the
  Lie algebra, a subspace stable under `ad 𝔞` is the sum of its intersections with them.
* `Submodule.exists_mem_lie_eq_of_disjoint_restrictedRootSpace_zero`: if such a subspace meets the
  centralizer of `𝔞` trivially, every `H ∈ 𝔞` on which no restricted root vanishes acts surjectively
  on it.
* `LinearMap.BilinForm.lieInvariant.apply_eq_zero_of_disjoint_restrictedRootSpace_zero`: it is then
  orthogonal to the centralizer of `𝔞` for every invariant bilinear form.
* `LieEquiv.IsCartanInvolution.iSup_restrictedRootSpace_eq_top`: the restricted root spaces of an
  abelian subspace of `𝔭` span `𝔤₀`;
  `LieEquiv.IsCartanInvolution.iSup_restrictedRootSpace_eq_top_of_isMaximalAbelianInP` is the form
  for a maximal abelian subspace.
* `LieEquiv.IsReductiveCartanInvolution.iSup_restrictedRootSpace_eq_top`: the same for a reductive
  Cartan involution of a finite-dimensional Lie algebra. The next results are stated for these, and
  apply to a Cartan involution `hθ : θ.IsCartanInvolution` through `hθ.isReductiveCartanInvolution`.
* `LieEquiv.IsReductiveCartanInvolution.isNilpotent_ad_of_mem_restrictedRootSpace`: consequently
  `ad x` is nilpotent for `x` in the restricted root space of a nonzero functional.
* `LieEquiv.IsReductiveCartanInvolution.isInternal_restrictedRootSpace`: `𝔤₀` is their internal
  direct sum.
* `LieEquiv.IsReductiveCartanInvolution.restrictedRootSpace_zero_sup_iSup_restrictedRoots_eq_top`:
  `𝔤₀ = 𝔤_0 + ∑_{λ ∈ Σ} 𝔤_λ`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §4.
-/

public section

open LieAlgebra Module

namespace Submodule

variable {R L : Type*} [CommRing R] [IsDomain R] [LieRing L] [LieAlgebra R L] [IsTorsionFree R L]
  {𝔞 : Submodule R L}

/-- **The eigenspaces of `ad H`, `H ∈ 𝔞`.** If the restricted root spaces of `𝔞` span `𝔤₀`, the
eigenspace of `ad H` of eigenvalue `c` is the sum of the restricted root spaces `𝔤_μ` with
`μ(H) = c`. -/
theorem eigenspace_ad_eq_iSup_restrictedRootSpace
    (hspan : ⨆ μ : Dual R 𝔞, 𝔞.restrictedRootSpace μ = ⊤) (H : 𝔞) (c : R) :
    (ad R L (H : L)).eigenspace c = ⨆ (μ : Dual R 𝔞) (_ : μ H = c), 𝔞.restrictedRootSpace μ := by
  set f : End R L := ad R L H
  set A := ⨆ (μ : Dual R 𝔞) (_ : μ H = c), 𝔞.restrictedRootSpace μ
  set E := ⨆ d ∈ ({c}ᶜ : Set R), f.eigenspace d
  have hA : A ≤ f.eigenspace c :=
    iSup₂_le fun μ hμ ↦ hμ ▸ restrictedRootSpace_le_eigenspace_ad H μ
  -- Every other restricted root space lies in an eigenspace of `ad H` of eigenvalue `≠ c`, so
  -- `𝔤₀ = A ⊔ E`, and `E` meets the `c`-eigenspace of `ad H` trivially.
  have htop : A ⊔ E = ⊤ := by
    refine eq_top_iff.mpr (hspan.symm.le.trans (iSup_le fun μ ↦ ?_))
    by_cases hμ : μ H = c
    · exact le_sup_of_le_left (le_iSup₂_of_le μ hμ le_rfl)
    · exact le_sup_of_le_right
        (le_iSup₂_of_le (μ H) hμ (restrictedRootSpace_le_eigenspace_ad H μ))
  have hdisj : Disjoint (f.eigenspace c) E :=
    (End.eigenspaces_iSupIndep f).disjoint_biSup (y := {c}ᶜ) (x := c) (by simp)
  refine le_antisymm ?_ hA
  rw [← inf_top_eq (f.eigenspace c), ← htop, inf_comm, sup_inf_assoc_of_le _ hA,
    hdisj.symm.eq_bot, sup_bot_eq]

/-- **The centralizer of an element of `𝔞`.** If the restricted root spaces of `𝔞` span `𝔤₀`, the
centralizer `ker (ad H)` of `H ∈ 𝔞` is the sum of the restricted root spaces `𝔤_μ` with
`μ(H) = 0`. -/
theorem ker_ad_eq_iSup_restrictedRootSpace
    (hspan : ⨆ μ : Dual R 𝔞, 𝔞.restrictedRootSpace μ = ⊤) (H : 𝔞) :
    LinearMap.ker (ad R L (H : L)) =
      ⨆ (μ : Dual R 𝔞) (_ : μ H = 0), 𝔞.restrictedRootSpace μ := by
  rw [← End.eigenspace_zero, eigenspace_ad_eq_iSup_restrictedRootSpace hspan]

/-- If the restricted root spaces of `𝔞` span `𝔤₀`, the sum of the eigenspaces of `ad H`, `H ∈ 𝔞`,
with nonnegative eigenvalue is the sum of the restricted root spaces `𝔤_μ` with `μ(H) ≥ 0`. -/
theorem nonnegEigenspaces_ad_eq_iSup_restrictedRootSpace [LE R]
    (hspan : ⨆ μ : Dual R 𝔞, 𝔞.restrictedRootSpace μ = ⊤) (H : 𝔞) :
    (ad R L (H : L)).nonnegEigenspaces =
      ⨆ (μ : Dual R 𝔞) (_ : 0 ≤ μ H), 𝔞.restrictedRootSpace μ := by
  refine le_antisymm (End.nonnegEigenspaces_le_iff.mpr fun c hc ↦ ?_) (iSup₂_le fun μ hμ ↦
    (restrictedRootSpace_le_eigenspace_ad H μ).trans (End.eigenspace_le_nonnegEigenspaces _ hμ))
  rw [eigenspace_ad_eq_iSup_restrictedRootSpace hspan]
  exact iSup₂_le fun μ hμ ↦ le_iSup₂_of_le μ (hμ ▸ hc) le_rfl

end Submodule

/-- **Restricted root spaces of commuting diagonalizable operators span.** If `𝔞` is an abelian
subspace of a finite-dimensional Lie algebra over a field and `ad H` is diagonalizable for every
`H ∈ 𝔞`, the restricted root spaces of `𝔞` span the Lie algebra. -/
theorem Submodule.iSup_restrictedRootSpace_eq_top_of_iSup_eigenspace_eq_top {K L : Type*}
    [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] {𝔞 : Submodule K L}
    (hab : ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0)
    (hdiag : ∀ H ∈ 𝔞, ⨆ c, (ad K L H).eigenspace c = ⊤) :
    ⨆ μ : Dual K 𝔞, 𝔞.restrictedRootSpace μ = ⊤ := by
  have hcomm : Pairwise fun H H' : 𝔞 ↦ Commute (ad K L H) (ad K L H') := fun H H' _ ↦
    TauCeti.LieAlgebra.commute_ad_of_lie_eq_zero (hab _ H.property _ H'.property)
  have h := TauCeti.iSup_iInf_eigenspace_eq_top_of_iSup_eigenspace_eq_top
    (fun H : 𝔞 ↦ ad K L H) hcomm fun H ↦ hdiag H H.property
  refine eq_top_iff.mpr (h.symm.le.trans (iSup_le fun χ ↦ ?_))
  by_cases hχ : ⨅ H : 𝔞, End.eigenspace (ad K L H) (χ H) = ⊥
  · exact hχ.le.trans bot_le
  obtain ⟨μ, rfl⟩ := Submodule.exists_dual_eq_of_iInf_eigenspace_ne_bot hχ
  exact le_iSup_of_le μ Submodule.restrictedRootSpace_eq_iInf.ge

/-- **Decomposition of an `ad 𝔞`-stable subspace**: if the restricted root spaces of `𝔞` span the
Lie algebra, a subspace stable under `ad 𝔞` is the sum of its intersections with them. -/
theorem Submodule.iSup_inf_restrictedRootSpace_of_iSup_eq_top {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] {𝔞 : Submodule K L} (hspan : ⨆ μ : Dual K 𝔞, 𝔞.restrictedRootSpace μ = ⊤)
    (p : Submodule K L) (hp : ∀ H ∈ 𝔞, ∀ x ∈ p, ⁅H, x⁆ ∈ p) :
    ⨆ μ : Dual K 𝔞, p ⊓ 𝔞.restrictedRootSpace μ = p := by
  simp only [restrictedRootSpace_eq_iInf] at hspan ⊢
  have h := inf_iSup_iInf_eigenspace (f := fun H : 𝔞 ↦ ad K L H) p
    (fun H x hx ↦ hp H H.property x hx) (fun (μ : Dual K 𝔞) H ↦ μ H)
  rw [← h, hspan, inf_top_eq]

section DisjointCentralizer

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {𝔞 p : Submodule K L}
  (hspan : ⨆ μ : Dual K 𝔞, 𝔞.restrictedRootSpace μ = ⊤) (hp : ∀ H ∈ 𝔞, ∀ x ∈ p, ⁅H, x⁆ ∈ p)
  (h0 : Disjoint (𝔞.restrictedRootSpace 0) p)

include hspan hp h0

/-- **A regular element acts surjectively on a stable subspace without zero weight.** Suppose that
the restricted root spaces of `𝔞` span the Lie algebra, and that the subspace `p` is stable under
`ad 𝔞` and meets the centralizer of `𝔞` trivially. If no restricted root vanishes on `H ∈ 𝔞`, then
every element of `p` is a bracket `⁅H, y⁆` with `y ∈ p`. -/
theorem Submodule.exists_mem_lie_eq_of_disjoint_restrictedRootSpace_zero {H : 𝔞}
    (hH : ∀ μ ∈ 𝔞.restrictedRoots, μ H ≠ 0) {x : L} (hx : x ∈ p) : ∃ y ∈ p, ⁅(H : L), y⁆ = x := by
  rw [← iSup_inf_restrictedRootSpace_of_iSup_eq_top hspan p hp] at hx
  induction hx using Submodule.iSup_induction' with
  | zero => exact ⟨0, p.zero_mem, lie_zero _⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨⟨y, hy, rfl⟩, z, hz, rfl⟩ := hx, hy
    exact ⟨y + z, p.add_mem hy hz, lie_add _ _ _⟩
  | mem μ z hz =>
    obtain rfl | hz0 := eq_or_ne z 0
    · exact ⟨0, p.zero_mem, lie_zero _⟩
    have hμ : μ ∈ 𝔞.restrictedRoots := mem_restrictedRoots.2
      ⟨fun h ↦ hz0 (disjoint_def.1 h0 z (h ▸ hz.2) hz.1), (Submodule.ne_bot_iff _).2 ⟨z, hz.2, hz0⟩⟩
    exact ⟨(μ H)⁻¹ • z, p.smul_mem _ hz.1, by
      rw [lie_smul, mem_restrictedRootSpace.1 hz.2 H, inv_smul_smul₀ (hH μ hμ)]⟩

/-- **The centralizer of `𝔞` is orthogonal to a stable subspace without zero weight.** If the
restricted root spaces of `𝔞` span the Lie algebra and the subspace `p` is stable under `ad 𝔞` and
meets the centralizer `𝔤_0` of `𝔞` trivially, then `𝔤_0` is orthogonal to `p` for every invariant
bilinear form. -/
theorem LinearMap.BilinForm.lieInvariant.apply_eq_zero_of_disjoint_restrictedRootSpace_zero
    {B : LinearMap.BilinForm K L} (hB : B.lieInvariant L) {x y : L}
    (hx : x ∈ 𝔞.restrictedRootSpace 0) (hy : y ∈ p) : B x y = 0 := by
  rw [← Submodule.iSup_inf_restrictedRootSpace_of_iSup_eq_top hspan p hp] at hy
  induction hy using Submodule.iSup_induction' with
  | zero => exact map_zero _
  | add _ _ _ _ hy hz => rw [map_add, hy, hz, add_zero]
  | mem μ z hz =>
    obtain rfl | hμ := eq_or_ne μ 0
    · rw [Submodule.disjoint_def.1 h0 z hz.2 hz.1, map_zero]
    · exact hB.apply_eq_zero_of_mem_restrictedRootSpace hx hz.2 (by rwa [zero_add])

end DisjointCentralizer

namespace LieEquiv.IsReductiveCartanInvolution

open Submodule

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] {θ : L ≃ₗ⁅ℝ⁆ L}
  {𝔞 : Submodule ℝ L}

/-- **The restricted root spaces span**, for a reductive Cartan involution `θ` of a
finite-dimensional real Lie algebra and an abelian subspace `𝔞` of `𝔭`. The centre is contained in
`𝔤_0`. -/
theorem iSup_restrictedRootSpace_eq_top (hθ : θ.IsReductiveCartanInvolution)
    (h𝔞 : 𝔞 ≤ θ.cartanP) (hab : ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0) :
    ⨆ μ : Dual ℝ 𝔞, 𝔞.restrictedRootSpace μ = ⊤ :=
  Submodule.iSup_restrictedRootSpace_eq_top_of_iSup_eigenspace_eq_top hab fun H hH ↦
    hθ.iSup_eigenspace_ad_eq_top <| by
      rw [mem_cartanP.mp (h𝔞 hH), neg_add_cancel]
      exact zero_mem _

/-- **`𝔤₀ = 𝔤_0 + ∑_{λ ∈ Σ} 𝔤_λ`**, for a reductive Cartan involution `θ` of a finite-dimensional
real Lie algebra and an abelian subspace `𝔞` of `𝔭`. -/
theorem restrictedRootSpace_zero_sup_iSup_restrictedRoots_eq_top
    (hθ : θ.IsReductiveCartanInvolution) (h𝔞 : 𝔞 ≤ θ.cartanP)
    (hab : ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0) :
    𝔞.restrictedRootSpace 0 ⊔ ⨆ μ ∈ 𝔞.restrictedRoots, 𝔞.restrictedRootSpace μ = ⊤ := by
  refine eq_top_iff.mpr ((hθ.iSup_restrictedRootSpace_eq_top h𝔞 hab).symm.le.trans ?_)
  refine (iSup_mono fun μ ↦ le_iSup (fun _ : True ↦ 𝔞.restrictedRootSpace μ) trivial).trans ?_
  exact iSup₂_restrictedRootSpace_le (fun _ ↦ le_sup_left)
    fun μ hμ _ ↦ le_sup_of_le_right (le_iSup₂_of_le μ hμ le_rfl)

/-- For a reductive Cartan involution `θ` of a finite-dimensional real Lie algebra and an abelian
subspace `𝔞` of `𝔭`, `ad x` is nilpotent for `x` in the restricted root space of a nonzero
functional. -/
theorem isNilpotent_ad_of_mem_restrictedRootSpace (hθ : θ.IsReductiveCartanInvolution)
    (h𝔞 : 𝔞 ≤ θ.cartanP) (hab : ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0) {μ : Dual ℝ 𝔞} (hμ : μ ≠ 0)
    {x : L} (hx : x ∈ 𝔞.restrictedRootSpace μ) : IsNilpotent (ad ℝ L x) :=
  Submodule.isNilpotent_ad_of_mem_restrictedRootSpace (hθ.iSup_restrictedRootSpace_eq_top h𝔞 hab)
    hμ hx

open scoped Classical in
/-- **The restricted root space decomposition.** For a reductive Cartan involution `θ` of a
finite-dimensional real Lie algebra and an abelian subspace `𝔞` of `𝔭`, the Lie algebra is the
internal direct sum of the restricted root spaces `𝔤_λ`, `λ ∈ 𝔞*`. -/
theorem isInternal_restrictedRootSpace (hθ : θ.IsReductiveCartanInvolution) (h𝔞 : 𝔞 ≤ θ.cartanP)
    (hab : ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0) : DirectSum.IsInternal 𝔞.restrictedRootSpace :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top iSupIndep_restrictedRootSpace
    (hθ.iSup_restrictedRootSpace_eq_top h𝔞 hab)

end LieEquiv.IsReductiveCartanInvolution

namespace LieEquiv.IsCartanInvolution

open Submodule

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {θ : L ≃ₗ⁅ℝ⁆ L} {𝔞 : Submodule ℝ L}

/-- **The restricted root spaces span.** For a Cartan involution `θ` of a real Lie algebra and an
abelian subspace `𝔞` of `𝔭`, the restricted root spaces `𝔤_λ`, `λ ∈ 𝔞*`, span the Lie
algebra. -/
theorem iSup_restrictedRootSpace_eq_top (hθ : θ.IsCartanInvolution) (h𝔞 : 𝔞 ≤ θ.cartanP)
    (hab : ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0) : ⨆ μ : Dual ℝ 𝔞, 𝔞.restrictedRootSpace μ = ⊤ :=
  have := hθ.finiteDimensional
  hθ.isReductiveCartanInvolution.iSup_restrictedRootSpace_eq_top h𝔞 hab

/-- The restricted root spaces of a maximal abelian subspace `𝔞` of `𝔭` span the Lie algebra. -/
theorem iSup_restrictedRootSpace_eq_top_of_isMaximalAbelianInP (hθ : θ.IsCartanInvolution)
    (h𝔞 : θ.IsMaximalAbelianInP 𝔞) : ⨆ μ : Dual ℝ 𝔞, 𝔞.restrictedRootSpace μ = ⊤ :=
  hθ.iSup_restrictedRootSpace_eq_top h𝔞.le_cartanP fun _ hx _ hy ↦ h𝔞.lie_eq_zero hx hy

end LieEquiv.IsCartanInvolution
