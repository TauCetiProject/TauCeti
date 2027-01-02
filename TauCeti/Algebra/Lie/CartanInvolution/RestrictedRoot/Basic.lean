/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.Decomposition
public import TauCeti.Algebra.Lie.MaximalCommuting
public import TauCeti.Algebra.Lie.Subalgebra.Centralizer
public import TauCeti.Algebra.Lie.Weights.Eigenvector
public import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
public import Mathlib.Algebra.Lie.InvariantForm
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Order.CompactlyGenerated.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Finiteness.Nilpotent
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.InvariantForm.Basic
import TauCeti.Algebra.Module.Submodule.AddSubMem
import TauCeti.LinearAlgebra.SesquilinearForm.AdjointPair

/-!
# Restricted root spaces and maximal abelian subspaces of `𝔭`

Let `𝔞` be a submodule of a Lie algebra `L` and `λ` a linear functional on `𝔞`. The *restricted
root space* `𝔤_λ = {x | [H, x] = λ(H) x for all H ∈ 𝔞}` is the joint eigenspace of the operators
`ad H`, `H ∈ 𝔞`, and the *restricted roots* are the nonzero `λ` with `𝔤_λ ≠ 0`. The bracket carries
`𝔤_λ × 𝔤_μ` into `𝔤_{λ + μ}`, the Killing form pairs `𝔤_λ` with `𝔤_μ` trivially unless
`λ + μ = 0`, and the restricted root spaces are independent, so a Noetherian `L` has finitely many
restricted roots.

The main case is that of a Cartan involution `θ` of a real semisimple Lie algebra, with `𝔞` a
maximal abelian subspace of the `-1`-eigenspace `𝔭` of `θ`. For any automorphism `θ` and any
`𝔞 ⊆ 𝔭`, `θ` maps `𝔤_λ` onto `𝔤_{-λ}`, so the restricted roots are symmetric under negation,
`λ` and `-λ` have the same multiplicity, and distinct restricted root spaces are orthogonal for
the twisted Killing form `B_θ`. For `𝔞` maximal abelian in `𝔭`, `𝔞` is its own centralizer in
`𝔭`, and, when `θ` is an involution and `2` is a unit, the centralizer `𝔤_0` of `𝔞` is the sum
of `𝔞` and its intersection `𝔪` with the fixed subalgebra `𝔨` of `θ`. Every element of `𝔭` lies
in a maximal abelian subspace of `𝔭`, by Zorn's lemma.

## Main definitions

* `Submodule.restrictedRootSpace`: the restricted root space `𝔤_λ` of `𝔞`.
* `Submodule.restrictedRoots`: the set `Σ` of restricted roots of `𝔞`.
* `LieEquiv.IsMaximalAbelianInP`: `𝔞` is maximal among the abelian subspaces of `𝔭`.

## Main results

* `Submodule.lie_mem_restrictedRootSpace`: `[𝔤_λ, 𝔤_μ] ⊆ 𝔤_{λ + μ}`.
* `Submodule.pow_ad_apply_mem_restrictedRootSpace`: `(ad x)^k 𝔤_ν ⊆ 𝔤_{ν + kμ}` for
  `x ∈ 𝔤_μ`.
* `Submodule.restrictedRootSpace_zero_eq_centralizer`: `𝔤_0` is the centralizer of `𝔞`.
* `Submodule.mem_restrictedRootSpace_span_singleton_iff`: for a line `𝔞 = R ∙ H`,
  `x ∈ 𝔤_μ ↔ [H, x] = μ(H) x`.
* `Submodule.mem_restrictedRootSpace_iff_of_span_eq_top`: membership in `𝔤_μ` can be tested on a
  family that spans `𝔞`.
* `LinearMap.BilinForm.lieInvariant.apply_eq_zero_of_mem_restrictedRootSpace`: `B(𝔤_λ, 𝔤_μ) = 0`
  unless `λ + μ = 0`, for every invariant bilinear form `B`;
  `Submodule.killingForm_eq_zero_of_mem_restrictedRootSpace` is the case of the Killing form.
* `Submodule.iSupIndep_restrictedRootSpace`, `Submodule.finite_restrictedRoots`: the restricted
  root spaces are independent, and there are finitely many restricted roots.
* `Submodule.isNilpotent_ad_of_mem_restrictedRootSpace`: if the restricted root spaces span a
  Noetherian Lie algebra over a domain of characteristic zero, then `ad x` is nilpotent for `x` in
  the restricted root space of a nonzero functional.
* `Submodule.exists_dual_eq_of_iInf_eigenspace_ne_bot`: a nonzero joint eigenspace of the
  operators `ad H`, `H ∈ 𝔞`, has a linear eigenvalue function.
* `LieEquiv.map_restrictedRootSpace`: `θ 𝔤_λ = 𝔤_{-λ}` for `𝔞 ⊆ 𝔭`, so that
  `-λ ∈ Σ ↔ λ ∈ Σ` (`LieEquiv.neg_mem_restrictedRoots_iff`) and `m_{-λ} = m_λ`
  (`LieEquiv.finrank_restrictedRootSpace_neg`); `LieEquiv.map_iSup₂_restrictedRootSpace` is the
  form for a sum of restricted root spaces, and `LieEquiv.map_iSup_nonneg_restrictedRootSpace`
  for the sum of the `𝔤_λ` with `λ(X) ≥ 0`.
* `LieEquiv.twistedKillingForm_eq_zero_of_mem_restrictedRootSpace`: distinct restricted root
  spaces are `B_θ`-orthogonal.
* `LieEquiv.bilinForm_lie_apply_self_of_mem_restrictedRootSpace`: `B(⁅θ x, x⁆, H) = μ(H) B_θ(x, x)`
  for `x ∈ 𝔤_μ` and a symmetric `ad`-invariant form `B`.
* `LieEquiv.exists_isMaximalAbelianInP_mem`: every element of `𝔭` lies in a maximal abelian
  subspace of `𝔭`.
* `LieEquiv.IsMaximalAbelianInP.restrictedRootSpace_zero_inf_cartanP`: `𝔞` is its own
  centralizer in `𝔭`.
* `LieEquiv.IsMaximalAbelianInP.lie_apply_self_mem`: `⁅θ x, x⁆ ∈ 𝔞` for `x ∈ 𝔤_μ`.
* `LieEquiv.IsMaximalAbelianInP.restrictedRootSpace_zero_eq_sup`: `𝔤_0 = 𝔪 + 𝔞` with
  `𝔪 = 𝔤_0 ∩ 𝔨`.
* `LieEquiv.IsMaximalAbelianInP.disjoint_restrictedRootSpace_zero_of_disjoint`: a subspace meeting
  `𝔨 + 𝔞` trivially meets `𝔤_0` trivially.
* `LieEquiv.IsMaximalAbelianInP.restrictedRootSpace_zero_eq_iff`: `𝔤_0 = 𝔞` exactly when
  `𝔪 = 0`.
* `LieEquiv.IsMaximalAbelianInP.map_of_injective`: the image of a maximal abelian subspace `𝔞` of
  `𝔭_θ` under an embedding intertwining `θ` with `θ'` is maximal abelian in `𝔭_θ'`, if the range of
  the embedding contains the centralizer of the image in `𝔭_θ'`.
* `LieEquiv.IsMaximalAbelianInP.map`: the image of a maximal abelian subspace of `𝔭` under an
  isomorphism `e` is maximal abelian in the `𝔭` of `e ∘ θ ∘ e⁻¹`.
* `LieEquiv.isMaximalAbelianInP_of_ker_ad_inf_cartanP_le`: an abelian subspace of `𝔭`
  containing the centralizer `Z_𝔭(H)` of one of its elements `H` is maximal abelian.
* `LieEquiv.IsMaximalAbelianInP.eq_of_ker_ad_inf_cartanP_le`: a maximal abelian subspace `𝔟` of
  `𝔭` containing `H` lies in, hence equals, any maximal abelian `𝔞 ⊇ Z_𝔭(H)`.
* `LieEquiv.IsMaximalAbelianInP.map_eq_of_apply_mem`: an isomorphism carrying `H'` with
  `Z_𝔭(H') ⊆ 𝔞'` into a maximal abelian subspace `𝔞` carries `𝔞'` onto `𝔞`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §4.
* S. Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Chapter VII, §2.
-/

public section

open LieAlgebra LieModule Module

namespace Submodule

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-! ### Restricted root spaces -/

/-- The restricted root space `𝔤_λ = {x | [H, x] = λ(H) x for all H ∈ 𝔞}` of a submodule `𝔞` of a
Lie algebra, for a linear functional `λ` on `𝔞`: the joint eigenspace of the operators `ad H`,
`H ∈ 𝔞`, with eigenvalues `λ(H)`. -/
def restrictedRootSpace (𝔞 : Submodule R L) (μ : Dual R 𝔞) : Submodule R L :=
  ⨅ H : 𝔞, End.eigenspace (ad R L H) (μ H)

/-- The restricted roots of a submodule `𝔞` of a Lie algebra: the nonzero linear functionals `λ`
on `𝔞` whose restricted root space `𝔤_λ` is nonzero. -/
def restrictedRoots (𝔞 : Submodule R L) : Set (Dual R 𝔞) :=
  {μ | μ ≠ 0 ∧ 𝔞.restrictedRootSpace μ ≠ ⊥}

variable {𝔞 : Submodule R L} {μ ν : Dual R 𝔞} {x y : L}

/-- The restricted root space `𝔤_λ` is the intersection of the eigenspaces of the `ad H`,
`H ∈ 𝔞`, with eigenvalues `λ(H)`. -/
theorem restrictedRootSpace_eq_iInf :
    𝔞.restrictedRootSpace μ = ⨅ H : 𝔞, End.eigenspace (ad R L H) (μ H) := by
  rw [restrictedRootSpace]

/-- The restricted root space `𝔤_λ` lies in the eigenspace of `ad H`, `H ∈ 𝔞`, of eigenvalue
`λ(H)`. -/
theorem restrictedRootSpace_le_eigenspace_ad (H : 𝔞) (μ : Dual R 𝔞) :
    𝔞.restrictedRootSpace μ ≤ (ad R L (H : L)).eigenspace (μ H) :=
  restrictedRootSpace_eq_iInf.trans_le (iInf_le _ H)

@[simp]
theorem mem_restrictedRootSpace :
    x ∈ 𝔞.restrictedRootSpace μ ↔ ∀ H : 𝔞, ⁅(H : L), x⁆ = μ H • x := by
  simp [restrictedRootSpace]

@[simp]
theorem mem_restrictedRoots : μ ∈ 𝔞.restrictedRoots ↔ μ ≠ 0 ∧ 𝔞.restrictedRootSpace μ ≠ ⊥ :=
  Iff.rfl

/-- To bound a sum `⨆ λ (_ : p λ), 𝔤_λ` of restricted root spaces, it suffices to bound `𝔤_0` and
the `𝔤_λ` with `λ` a restricted root: the restricted root spaces of the other functionals are
zero. -/
theorem iSup₂_restrictedRootSpace_le {p : Dual R 𝔞 → Prop} {N : Submodule R L}
    (h0 : p 0 → 𝔞.restrictedRootSpace 0 ≤ N)
    (h : ∀ μ ∈ 𝔞.restrictedRoots, p μ → 𝔞.restrictedRootSpace μ ≤ N) :
    ⨆ (μ : Dual R 𝔞) (_ : p μ), 𝔞.restrictedRootSpace μ ≤ N := by
  refine iSup₂_le fun μ hμ ↦ ?_
  by_cases hμ0 : μ = 0
  · subst hμ0
    exact h0 hμ
  by_cases hbot : 𝔞.restrictedRootSpace μ = ⊥
  · exact hbot.le.trans bot_le
  exact h μ (mem_restrictedRoots.mpr ⟨hμ0, hbot⟩) hμ

/-- If a predicate `p` holds on a restricted root exactly when it lies in `S ⊆ Σ`, the sum of the
restricted root spaces `𝔤_λ` with `p λ` is the sum over `S`, plus `𝔤_0` when `p 0`. -/
theorem iSup₂_restrictedRootSpace_eq_sup {p : Dual R 𝔞 → Prop} {S : Set (Dual R 𝔞)}
    (hS : S ⊆ 𝔞.restrictedRoots) (hp : ∀ μ ∈ 𝔞.restrictedRoots, p μ ↔ μ ∈ S) :
    ⨆ (μ : Dual R 𝔞) (_ : p μ), 𝔞.restrictedRootSpace μ =
      (⨆ _ : p 0, 𝔞.restrictedRootSpace 0) ⊔ ⨆ μ ∈ S, 𝔞.restrictedRootSpace μ :=
  le_antisymm (iSup₂_restrictedRootSpace_le (fun h ↦ le_sup_of_le_left (le_iSup_of_le h le_rfl))
      fun μ hμ h ↦ le_sup_of_le_right (le_iSup₂_of_le μ ((hp μ hμ).mp h) le_rfl))
    (sup_le (iSup_le fun h ↦ le_iSup₂_of_le 0 h le_rfl)
      (iSup₂_le fun μ hμ ↦ le_iSup₂_of_le μ ((hp μ (hS hμ)).mpr hμ) le_rfl))

/-- The restricted root space `𝔤_0` is the centralizer of `𝔞`. -/
theorem mem_restrictedRootSpace_zero :
    x ∈ 𝔞.restrictedRootSpace 0 ↔ ∀ H : 𝔞, ⁅(H : L), x⁆ = 0 := by
  simp [mem_restrictedRootSpace]

variable (𝔞) in
/-- The restricted root space `𝔤_0` is the centralizer of `𝔞`, as an equality of submodules. -/
theorem restrictedRootSpace_zero_eq_centralizer :
    𝔞.restrictedRootSpace 0 = (LieSubalgebra.centralizer R (𝔞 : Set L)).toSubmodule := by
  ext
  simp

/-- For a line `𝔞 = R ∙ H`, membership in `𝔤_μ` is the single eigenvector equation
`[H, x] = μ(H) x`. -/
theorem mem_restrictedRootSpace_span_singleton_iff {H : L} {μ : Dual R (R ∙ H)} :
    x ∈ (R ∙ H).restrictedRootSpace μ ↔ ⁅H, x⁆ = μ ⟨H, mem_span_singleton_self H⟩ • x := by
  refine ⟨fun h ↦ mem_restrictedRootSpace.mp h ⟨H, mem_span_singleton_self H⟩, fun h ↦ ?_⟩
  refine mem_restrictedRootSpace.mpr fun ⟨y, hy⟩ ↦ ?_
  obtain ⟨c, rfl⟩ := mem_span_singleton.mp hy
  rw [← SetLike.mk_smul_mk (r := c) (hx := mem_span_singleton_self H), map_smul, smul_eq_mul,
    mul_smul, ← h, coe_smul, smul_lie]

/-- Membership in `𝔤_μ` can be tested on a family that spans `𝔞`: `x ∈ 𝔤_μ` exactly when
`[v i, x] = μ(v i) x` for every `i`. -/
theorem mem_restrictedRootSpace_iff_of_span_eq_top {ι : Sort*} {v : ι → 𝔞}
    (hv : span R (Set.range v) = ⊤) :
    x ∈ 𝔞.restrictedRootSpace μ ↔ ∀ i, ⁅(v i : L), x⁆ = μ (v i) • x := by
  refine ⟨fun h i ↦ mem_restrictedRootSpace.mp h (v i),
    fun h ↦ mem_restrictedRootSpace.mpr fun H ↦ ?_⟩
  -- the linear maps `H ↦ [H, x]` and `H ↦ μ(H) x` on `𝔞` agree on the spanning family
  have key : ((ad R L : L →ₗ[R] End R L).flip x).comp 𝔞.subtype = μ.smulRight x :=
    LinearMap.ext_on_range hv fun i ↦ by simpa using h i
  simpa using LinearMap.congr_fun key H

/-- An abelian submodule `𝔞` lies in its centralizer `𝔤_0`. -/
theorem le_restrictedRootSpace_zero (h𝔞 : ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0) :
    𝔞 ≤ 𝔞.restrictedRootSpace 0 :=
  fun x hx ↦ mem_restrictedRootSpace_zero.mpr fun H ↦ h𝔞 H H.property x hx

/-- The bracket carries `𝔤_λ × 𝔤_μ` into `𝔤_{λ + μ}`. -/
theorem lie_mem_restrictedRootSpace (hx : x ∈ 𝔞.restrictedRootSpace μ)
    (hy : y ∈ 𝔞.restrictedRootSpace ν) : ⁅x, y⁆ ∈ 𝔞.restrictedRootSpace (μ + ν) := by
  rw [restrictedRootSpace_eq_iInf] at hx hy ⊢
  rw [ad_eq_toEnd] at hy ⊢
  simp only [LinearMap.add_apply]
  exact TauCeti.lie_mem_iInf_eigenspace_toEnd_add (H := ((↑) : 𝔞 → L)) hx hy

/-- The powers of `ad x` for `x ∈ 𝔤_μ` carry `𝔤_ν` into `𝔤_{ν + kμ}`. Analogue of Mathlib's
`LieAlgebra.toEnd_pow_apply_mem` for root spaces of a Cartan subalgebra. -/
theorem pow_ad_apply_mem_restrictedRootSpace (hx : x ∈ 𝔞.restrictedRootSpace μ) (k : ℕ)
    (hy : y ∈ 𝔞.restrictedRootSpace ν) :
    ((ad R L x) ^ k) y ∈ 𝔞.restrictedRootSpace (ν + k • μ) := by
  induction k with
  | zero => simpa using hy
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ad_apply]
    convert lie_mem_restrictedRootSpace hx ih using 2
    rw [succ_nsmul]
    abel

/-- An invariant bilinear form pairs `𝔤_λ` and `𝔤_μ` trivially unless `λ + μ = 0`. -/
theorem _root_.LinearMap.BilinForm.lieInvariant.apply_eq_zero_of_mem_restrictedRootSpace
    [NoZeroDivisors R] {B : LinearMap.BilinForm R L} (hB : B.lieInvariant L)
    (hx : x ∈ 𝔞.restrictedRootSpace μ) (hy : y ∈ 𝔞.restrictedRootSpace ν) (h : μ + ν ≠ 0) :
    B x y = 0 := by
  obtain ⟨H, hH⟩ := not_forall.mp fun h' ↦ h (LinearMap.ext h')
  have hskew := hB.isSkewAdjoint_toEnd (H : L)
  rw [← ad_eq_toEnd] at hskew
  rw [LinearMap.add_apply] at hH
  exact hskew.apply_eq_zero_of_mem_genEigenspace (.of_ne_zero hH)
    (restrictedRootSpace_le_eigenspace_ad H μ hx) (restrictedRootSpace_le_eigenspace_ad H ν hy)

/-- The Killing form pairs `𝔤_λ` and `𝔤_μ` trivially unless `λ + μ = 0`. -/
theorem killingForm_eq_zero_of_mem_restrictedRootSpace [NoZeroDivisors R]
    (hx : x ∈ 𝔞.restrictedRootSpace μ) (hy : y ∈ 𝔞.restrictedRootSpace ν) (h : μ + ν ≠ 0) :
    killingForm R L x y = 0 :=
  (traceForm_lieInvariant R L L).apply_eq_zero_of_mem_restrictedRootSpace hx hy h

/-- The restricted root spaces of `𝔞` are independent. -/
theorem iSupIndep_restrictedRootSpace [IsDomain R] [IsTorsionFree R L] :
    iSupIndep 𝔞.restrictedRootSpace := by
  have h𝔤 : 𝔞.restrictedRootSpace =
      (fun χ : 𝔞 → R ↦ ⨅ H : 𝔞, End.eigenspace (ad R L H) (χ H)) ∘ (⇑) :=
    funext fun _ ↦ restrictedRootSpace_eq_iInf
  rw [h𝔤]
  exact (TauCeti.iSupIndep_iInf_eigenspace fun H : 𝔞 ↦ ad R L H).comp DFunLike.coe_injective

/-- **Eigenvalue functions of `ad 𝔞` are linear.** If the joint eigenspace of the operators
`ad H`, `H ∈ 𝔞`, for eigenvalues `χ H` is nonzero, then `χ` is a linear functional on `𝔞`. -/
theorem exists_dual_eq_of_iInf_eigenspace_ne_bot [IsDomain R] [IsTorsionFree R L] {χ : 𝔞 → R}
    (hχ : ⨅ H : 𝔞, End.eigenspace (ad R L H) (χ H) ≠ ⊥) : ∃ μ : Dual R 𝔞, ⇑μ = χ := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hχ
  exact TauCeti.exists_dual_eq_of_forall_lie_eq_smul hx0 fun H ↦ by
    simpa using (Submodule.mem_iInf _).mp hx H

/-- A Noetherian Lie algebra has finitely many restricted roots for each submodule `𝔞`. -/
theorem finite_restrictedRoots [IsDomain R] [IsTorsionFree R L] [IsNoetherian R L] :
    𝔞.restrictedRoots.Finite :=
  (finite_ne_bot_of_iSupIndep iSupIndep_restrictedRootSpace).subset fun _ hμ ↦ hμ.2

/-- **`ad x` is nilpotent on a nonzero restricted root space.** If the restricted root spaces of
`𝔞` span a Noetherian Lie algebra over a domain of characteristic zero, and `x ∈ 𝔤_μ` with
`μ ≠ 0`, then `ad x` is nilpotent: `(ad x)^k` carries `𝔤_ν` into `𝔤_{ν + kμ}`, and only finitely
many restricted root spaces are nonzero. Adapted from Mathlib's
`LieModule.isNilpotent_toEnd_of_mem_rootSpace` for root spaces of a Cartan subalgebra. -/
theorem isNilpotent_ad_of_mem_restrictedRootSpace [IsDomain R] [CharZero R] [IsTorsionFree R L]
    [IsNoetherian R L] (hspan : ⨆ ν : Dual R 𝔞, 𝔞.restrictedRootSpace ν = ⊤) (hμ : μ ≠ 0)
    (hx : x ∈ 𝔞.restrictedRootSpace μ) : IsNilpotent (ad R L x) := by
  have hfin : {ν : Dual R 𝔞 | 𝔞.restrictedRootSpace ν ≠ ⊥}.Finite :=
    finite_ne_bot_of_iSupIndep iSupIndep_restrictedRootSpace
  obtain ⟨H, hH⟩ := not_forall.mp fun h ↦ hμ (LinearMap.ext h)
  have hone (ν : Dual R 𝔞) {z : L} (hz : z ∈ 𝔞.restrictedRootSpace ν) :
      ∃ k, ((ad R L x) ^ k) z = 0 := by
    have hinj : Function.Injective fun k : ℕ ↦ ν + k • μ := fun k l hkl ↦ by
      have h := LinearMap.congr_fun (add_left_cancel hkl) H
      simp only [LinearMap.smul_apply, nsmul_eq_mul] at h
      exact_mod_cast mul_right_cancel₀ hH h
    obtain ⟨k, hk⟩ : ∃ k : ℕ, 𝔞.restrictedRootSpace (ν + k • μ) = ⊥ := by
      by_contra! h
      exact Set.infinite_of_injective_forall_mem hinj h hfin
    exact ⟨k, (Submodule.eq_bot_iff _).mp hk _ (pow_ad_apply_mem_restrictedRootSpace hx k hz)⟩
  refine End.isNilpotent_iff_of_finite.mpr fun y ↦ ?_
  have hy : y ∈ ⨆ ν : Dual R 𝔞, 𝔞.restrictedRootSpace ν := hspan ▸ mem_top
  refine iSup_induction _ (motive := fun y ↦ ∃ k, ((ad R L x) ^ k) y = 0) hy hone
    ⟨0, map_zero _⟩ fun z w ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨max a b, ?_⟩
  rw [map_add, End.pow_map_zero_of_le (le_max_left a b) ha,
    End.pow_map_zero_of_le (le_max_right a b) hb, add_zero]

/-- The zero subspace has the whole Lie algebra as its only restricted root space. -/
@[simp]
theorem restrictedRootSpace_bot (μ : Dual R (⊥ : Submodule R L)) :
    (⊥ : Submodule R L).restrictedRootSpace μ = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ mem_restrictedRootSpace.mpr fun H ↦ by
    simp [Subsingleton.elim H 0]

/-- The zero subspace has no restricted roots. -/
@[simp]
theorem restrictedRoots_bot : (⊥ : Submodule R L).restrictedRoots = ∅ :=
  Set.eq_empty_of_forall_notMem fun μ hμ ↦ hμ.1 (Subsingleton.elim μ 0)

end Submodule

namespace LieEquiv

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {θ : L ≃ₗ⁅R⁆ L}
  {𝔞 : Submodule R L} {μ ν : Dual R 𝔞} {x y : L}

open Submodule

/-! ### Restricted root spaces of a subspace of `𝔭` -/

/-- For `𝔞 ⊆ 𝔭`, an automorphism `θ` maps `𝔤_λ` into `𝔤_{-λ}`. -/
theorem apply_mem_restrictedRootSpace_neg (h𝔞 : 𝔞 ≤ θ.cartanP)
    (hx : x ∈ 𝔞.restrictedRootSpace μ) : θ x ∈ 𝔞.restrictedRootSpace (-μ) := by
  rw [mem_restrictedRootSpace] at hx ⊢
  intro H
  have h := congrArg θ (hx H)
  rw [map_lie, mem_cartanP.mp (h𝔞 H.property), neg_lie, map_smul] at h
  rw [LinearMap.neg_apply, neg_smul, ← h, neg_neg]

/-- For `𝔞 ⊆ 𝔭`, an automorphism `θ` maps `𝔤_λ` onto `𝔤_{-λ}`. -/
theorem map_restrictedRootSpace (h𝔞 : 𝔞 ≤ θ.cartanP) (μ : Dual R 𝔞) :
    (𝔞.restrictedRootSpace μ).map (θ : L →ₗ[R] L) = 𝔞.restrictedRootSpace (-μ) := by
  refine le_antisymm (map_le_iff_le_comap.mpr fun x hx ↦ apply_mem_restrictedRootSpace_neg h𝔞 hx)
    fun y hy ↦ ⟨θ.symm y, ?_, θ.apply_symm_apply y⟩
  simpa using apply_mem_restrictedRootSpace_neg (θ := θ.symm) (cartanP_symm θ ▸ h𝔞) hy

/-- For `𝔞 ⊆ 𝔭`, an automorphism `θ` maps the sum of the restricted root spaces `𝔤_λ` with `p λ`
onto the sum of those with `p (-λ)`. -/
theorem map_iSup₂_restrictedRootSpace (h𝔞 : 𝔞 ≤ θ.cartanP) (p : Dual R 𝔞 → Prop) :
    (⨆ (μ : Dual R 𝔞) (_ : p μ), 𝔞.restrictedRootSpace μ).map (θ : L →ₗ[R] L) =
      ⨆ (μ : Dual R 𝔞) (_ : p (-μ)), 𝔞.restrictedRootSpace μ := by
  simp only [Submodule.map_iSup, map_restrictedRootSpace h𝔞]
  exact le_antisymm (iSup₂_le fun μ h ↦ le_iSup₂_of_le (-μ) (by rwa [neg_neg]) le_rfl)
    (iSup₂_le fun μ h ↦ le_iSup₂_of_le (-μ) h (by rw [neg_neg]))

/-- For `𝔞 ⊆ 𝔭`, an automorphism `θ` maps the sum of the restricted root spaces `𝔤_λ` with
`λ(X) ≥ 0` onto the sum of those with `λ(X) ≤ 0`. -/
theorem map_iSup_nonneg_restrictedRootSpace [PartialOrder R] [IsOrderedAddMonoid R]
    (h𝔞 : 𝔞 ≤ θ.cartanP) (X : 𝔞) :
    (⨆ (μ : Dual R 𝔞) (_ : 0 ≤ μ X), 𝔞.restrictedRootSpace μ).map (θ : L →ₗ[R] L) =
      ⨆ (μ : Dual R 𝔞) (_ : μ X ≤ 0), 𝔞.restrictedRootSpace μ := by
  simp only [map_iSup₂_restrictedRootSpace h𝔞, LinearMap.neg_apply, neg_nonneg]

/-- For `𝔞 ⊆ 𝔭`, `-λ` is a restricted root exactly when `λ` is. -/
theorem neg_mem_restrictedRoots_iff (h𝔞 : 𝔞 ≤ θ.cartanP) :
    -μ ∈ 𝔞.restrictedRoots ↔ μ ∈ 𝔞.restrictedRoots := by
  simp only [mem_restrictedRoots, ne_eq, neg_eq_zero, ← map_restrictedRootSpace h𝔞,
    Submodule.map_eq_bot_iff]

/-- For `𝔞 ⊆ 𝔭`, the restricted roots `λ` and `-λ` have the same multiplicity. -/
theorem finrank_restrictedRootSpace_neg (h𝔞 : 𝔞 ≤ θ.cartanP) (μ : Dual R 𝔞) :
    finrank R (𝔞.restrictedRootSpace (-μ)) = finrank R (𝔞.restrictedRootSpace μ) := by
  rw [← map_restrictedRootSpace h𝔞]
  exact θ.toLinearEquiv.finrank_map_eq _

/-- For `𝔞 ⊆ 𝔭`, distinct restricted root spaces are orthogonal for the twisted Killing form
`B_θ(x, y) = -B(x, θ y)`. -/
theorem twistedKillingForm_eq_zero_of_mem_restrictedRootSpace [NoZeroDivisors R]
    (h𝔞 : 𝔞 ≤ θ.cartanP) (hx : x ∈ 𝔞.restrictedRootSpace μ) (hy : y ∈ 𝔞.restrictedRootSpace ν)
    (h : μ ≠ ν) : θ.twistedKillingForm x y = 0 := by
  rw [twistedKillingForm_apply, neg_eq_zero]
  exact killingForm_eq_zero_of_mem_restrictedRootSpace hx
    (apply_mem_restrictedRootSpace_neg h𝔞 hy) (by rwa [← sub_eq_add_neg, sub_ne_zero])

/-- For `x ∈ 𝔤_μ` and a symmetric `ad`-invariant form `B`, the bracket `⁅θ x, x⁆` pairs with
`H ∈ 𝔞` to `B(⁅θ x, x⁆, H) = μ(H) B_θ(x, x)`, where `B_θ` is the twisted form of `B`. -/
theorem bilinForm_lie_apply_self_of_mem_restrictedRootSpace {B : LinearMap.BilinForm R L}
    (hB : B.IsSymm) (hBL : B.lieInvariant L) (hx : x ∈ 𝔞.restrictedRootSpace μ) (H : 𝔞) :
    B ⁅θ x, x⁆ H = μ H * θ.twistedForm B x x := by
  have hxH : ⁅x, (H : L)⁆ = -(μ H • x) := by rw [← lie_skew, mem_restrictedRootSpace.mp hx H]
  rw [← lie_skew, map_neg, LinearMap.neg_apply, hBL x (θ x) H]
  simp [hxH, hB.eq (θ x) x]

/-! ### Maximal abelian subspaces of `𝔭` -/

variable (θ) in
/-- A maximal abelian subspace of `𝔭`: a submodule `𝔞` of the `-1`-eigenspace `𝔭` of `θ` on
which the bracket vanishes, maximal under inclusion among such submodules
(`Submodule.IsMaximalAbelianIn` for `S = 𝔭`). -/
def IsMaximalAbelianInP (𝔞 : Submodule R L) : Prop :=
  𝔞.IsMaximalAbelianIn θ.cartanP

/-- `IsMaximalAbelianInP` is `Submodule.IsMaximalAbelianIn` for `S = 𝔭`. -/
theorem isMaximalAbelianInP_iff_isMaximalAbelianIn :
    θ.IsMaximalAbelianInP 𝔞 ↔ 𝔞.IsMaximalAbelianIn θ.cartanP :=
  Iff.rfl

namespace IsMaximalAbelianInP

theorem le_cartanP (h𝔞 : θ.IsMaximalAbelianInP 𝔞) : 𝔞 ≤ θ.cartanP :=
  (isMaximalAbelianInP_iff_isMaximalAbelianIn.mp h𝔞).le

theorem lie_eq_zero (h𝔞 : θ.IsMaximalAbelianInP 𝔞) (hx : x ∈ 𝔞) (hy : y ∈ 𝔞) : ⁅x, y⁆ = 0 :=
  (isMaximalAbelianInP_iff_isMaximalAbelianIn.mp h𝔞).lie_eq_zero hx hy

/-- A maximal abelian subspace `𝔞` of `𝔭` lies in its centralizer `𝔤_0`. -/
theorem le_restrictedRootSpace_zero (h𝔞 : θ.IsMaximalAbelianInP 𝔞) :
    𝔞 ≤ 𝔞.restrictedRootSpace 0 :=
  Submodule.le_restrictedRootSpace_zero fun _ hx _ hy ↦ h𝔞.lie_eq_zero hx hy

/-- A maximal abelian subspace `𝔞` of `𝔭` is its own centralizer in `𝔭`: `𝔤_0 ∩ 𝔭 = 𝔞`. -/
theorem restrictedRootSpace_zero_inf_cartanP (h𝔞 : θ.IsMaximalAbelianInP 𝔞) :
    𝔞.restrictedRootSpace 0 ⊓ θ.cartanP = 𝔞 := by
  refine le_antisymm (fun x ⟨hx0, hxp⟩ ↦ ?_) (le_inf h𝔞.le_restrictedRootSpace_zero h𝔞.le_cartanP)
  exact (isMaximalAbelianInP_iff_isMaximalAbelianIn.mp h𝔞).mem_of_forall_lie_eq_zero hxp
    fun t ht ↦ mem_restrictedRootSpace_zero.mp hx0 ⟨t, ht⟩

/-- For an involution `θ`, a maximal abelian subspace `𝔞` of `𝔭` and `x ∈ 𝔤_μ`, the bracket
`⁅θ x, x⁆` lies in `𝔤_0 ∩ 𝔭 = 𝔞`. -/
theorem lie_apply_self_mem (h𝔞 : θ.IsMaximalAbelianInP 𝔞) (hθ : Function.Involutive θ)
    (hx : x ∈ 𝔞.restrictedRootSpace μ) : ⁅θ x, x⁆ ∈ 𝔞 := by
  rw [← h𝔞.restrictedRootSpace_zero_inf_cartanP]
  refine mem_inf.mpr ⟨?_, mem_cartanP.mpr ?_⟩
  · simpa only [neg_add_cancel] using
      lie_mem_restrictedRootSpace (apply_mem_restrictedRootSpace_neg h𝔞.le_cartanP hx) hx
  · rw [map_lie, hθ x, lie_skew]

/-- The centralizer `𝔤_0` of a maximal abelian subspace `𝔞` of `𝔭` is the sum of `𝔞` and
`𝔪 = 𝔤_0 ∩ 𝔨`, for an involution when `2` is a unit. This states only the sum; that it is
direct, as `𝔞 ⊆ 𝔭` and `𝔨` and `𝔭` are complementary
(`LieEquiv.isCompl_fixedSubalgebra_cartanP`), is not stated as a lemma. For `𝔤_0 = 𝔞` exactly
when `𝔪 = 0`, see `LieEquiv.IsMaximalAbelianInP.restrictedRootSpace_zero_eq_iff`. -/
theorem restrictedRootSpace_zero_eq_sup (h2 : IsUnit (2 : R)) (hθ : Function.Involutive θ)
    (h𝔞 : θ.IsMaximalAbelianInP 𝔞) :
    𝔞.restrictedRootSpace 0 =
      𝔞.restrictedRootSpace 0 ⊓ θ.toLieHom.fixedSubalgebra.toSubmodule ⊔ 𝔞 := by
  refine le_antisymm (fun x hx ↦ ?_) (sup_le inf_le_left h𝔞.le_restrictedRootSpace_zero)
  have hθx : θ x ∈ 𝔞.restrictedRootSpace 0 := by
    simpa using apply_mem_restrictedRootSpace_neg h𝔞.le_cartanP hx
  -- `x + θ x` is the `𝔨`-component and `x - θ x` the `𝔭`-component of `2 x`.
  refine Submodule.mem_of_add_mem_of_sub_mem h2
    (mem_sup_left ⟨add_mem hx hθx, add_apply_mem_fixedSubalgebra hθ x⟩) (mem_sup_right ?_)
  rw [← h𝔞.restrictedRootSpace_zero_inf_cartanP]
  exact ⟨sub_mem hx hθx, sub_apply_mem_cartanP hθ x⟩

/-- **A complement of `𝔨 + 𝔞` has no zero weight.** If `𝔞` is maximal abelian in `𝔭`, a
subspace meeting `𝔨 + 𝔞` trivially meets the centralizer `𝔤_0` of `𝔞` trivially. -/
theorem disjoint_restrictedRootSpace_zero_of_disjoint {𝔫 : Submodule R L}
    (h𝔞 : θ.IsMaximalAbelianInP 𝔞) (h2 : IsUnit (2 : R)) (hθ : Function.Involutive θ)
    (h : Disjoint (θ.toLieHom.fixedSubalgebra.toSubmodule ⊔ 𝔞) 𝔫) :
    Disjoint (𝔞.restrictedRootSpace 0) 𝔫 :=
  -- `𝔤_0 = 𝔪 + 𝔞 ⊆ 𝔨 + 𝔞`
  h.mono_left <| (h𝔞.restrictedRootSpace_zero_eq_sup h2 hθ).trans_le <|
    sup_le_sup_right inf_le_right _

/-- **`𝔤_0 = 𝔞` exactly when `𝔪 = 0`**: the centralizer of a maximal abelian subspace `𝔞` of
`𝔭` is `𝔞` itself exactly when `𝔪 = 𝔤_0 ∩ 𝔨` vanishes. -/
theorem restrictedRootSpace_zero_eq_iff (h2 : IsUnit (2 : R)) (hθ : Function.Involutive θ)
    (h𝔞 : θ.IsMaximalAbelianInP 𝔞) :
    𝔞.restrictedRootSpace 0 = 𝔞 ↔
      𝔞.restrictedRootSpace 0 ⊓ θ.toLieHom.fixedSubalgebra.toSubmodule = ⊥ := by
  constructor
  · intro h
    rw [h, eq_bot_iff]
    refine le_trans (inf_le_inf_right _ h𝔞.le_cartanP) ?_
    rw [inf_comm]
    exact (θ.isCompl_fixedSubalgebra_cartanP h2 hθ).disjoint.le_bot
  · intro h
    rw [h𝔞.restrictedRootSpace_zero_eq_sup h2 hθ, h, bot_sup_eq]

variable {L' : Type*} [LieRing L'] [LieAlgebra R L'] in
/-- **Maximal abelian subspaces along an embedding.** Let `f : L → L'` be an injective morphism
intertwining `θ` with `θ'`, and `𝔞` a maximal abelian subspace of the `-1`-eigenspace of `θ`. If
every element of the `-1`-eigenspace of `θ'` commuting with `f(𝔞)` lies in the range of `f`, then
`f(𝔞)` is a maximal abelian subspace of the `-1`-eigenspace of `θ'`. -/
theorem map_of_injective {θ' : L' ≃ₗ⁅R⁆ L'} (h𝔞 : θ.IsMaximalAbelianInP 𝔞) (f : L →ₗ⁅R⁆ L')
    (hf : Function.Injective f) (hθ : ∀ x, f (θ x) = θ' (f x))
    (hrange : ∀ y ∈ θ'.cartanP, (∀ x ∈ 𝔞, ⁅f x, y⁆ = 0) → y ∈ f.range) :
    θ'.IsMaximalAbelianInP (𝔞.map (f : L →ₗ[R] L')) := by
  refine isMaximalAbelianInP_iff_isMaximalAbelianIn.mpr <| .mk ?_ ?_ fun 𝔟 h𝔟p h𝔟ab hle y hy ↦ ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_cartanP, LieHom.coe_toLinearMap, ← hθ, mem_cartanP.mp (h𝔞.le_cartanP hx), map_neg]
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [LieHom.coe_toLinearMap, ← LieHom.map_lie, h𝔞.lie_eq_zero hx hy, map_zero]
  have hcomm (x) (hx : x ∈ 𝔞) : ⁅f x, y⁆ = 0 := h𝔟ab _ (hle (mem_map_of_mem hx)) y hy
  obtain ⟨x, rfl⟩ := (LieHom.mem_range f y).mp (hrange y (h𝔟p hy) hcomm)
  refine mem_map_of_mem <|
    (isMaximalAbelianInP_iff_isMaximalAbelianIn.mp h𝔞).mem_of_forall_lie_eq_zero
      (mem_cartanP.mpr <| hf ?_) fun t ht ↦ hf ?_
  · rw [hθ, mem_cartanP.mp (h𝔟p hy), map_neg]
  · rw [LieHom.map_lie, hcomm t ht, map_zero]

variable {L' : Type*} [LieRing L'] [LieAlgebra R L'] in
/-- The image under `e` of a maximal abelian subspace of the `-1`-eigenspace of `θ` is a maximal
abelian subspace of the `-1`-eigenspace of `e ∘ θ ∘ e⁻¹`. -/
theorem map (h𝔞 : θ.IsMaximalAbelianInP 𝔞) (e : L ≃ₗ⁅R⁆ L') :
    (e.conj θ).IsMaximalAbelianInP (𝔞.map (e.toLinearEquiv : L →ₗ[R] L')) :=
  h𝔞.map_of_injective e.toLieHom e.injective (by simp) fun y _ _ ↦
    (LieHom.mem_range _ y).mpr (e.surjective y)

end IsMaximalAbelianInP

/-! ### Centralizers of elements and maximal abelian subspaces of `𝔭` -/

section Centralizer

variable {𝔟 : Submodule R L} {H : L}

/-- An abelian subspace of `𝔭` lies in the centralizer in `𝔭` of each of its elements. -/
private theorem le_ker_ad_inf_cartanP (h𝔟 : 𝔟 ≤ θ.cartanP) (hab : ∀ x ∈ 𝔟, ∀ y ∈ 𝔟, ⁅x, y⁆ = 0)
    (hH : H ∈ 𝔟) : 𝔟 ≤ LinearMap.ker (ad R L H) ⊓ θ.cartanP :=
  fun _ hx ↦ ⟨LinearMap.mem_ker.mpr (hab H hH _ hx), h𝔟 hx⟩

/-- An abelian subspace `𝔞` of `𝔭` that contains the centralizer `Z_𝔭(H)` of one of its elements
`H` is maximal abelian in `𝔭`. -/
theorem isMaximalAbelianInP_of_ker_ad_inf_cartanP_le (h𝔞 : 𝔞 ≤ θ.cartanP)
    (hab : ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0) (hH𝔞 : H ∈ 𝔞)
    (hH : LinearMap.ker (ad R L H) ⊓ θ.cartanP ≤ 𝔞) : θ.IsMaximalAbelianInP 𝔞 :=
  isMaximalAbelianInP_iff_isMaximalAbelianIn.mpr <| .mk h𝔞 hab
    fun _ h𝔟 h𝔟ab h𝔞𝔟 ↦ (le_ker_ad_inf_cartanP h𝔟 h𝔟ab (h𝔞𝔟 hH𝔞)).trans hH

/-- **Uniqueness of the maximal abelian subspace through `H`.** If a maximal abelian subspace `𝔞`
of `𝔭` contains the centralizer `Z_𝔭(H)`, then every maximal abelian subspace of `𝔭` containing
`H` equals `𝔞`. -/
theorem IsMaximalAbelianInP.eq_of_ker_ad_inf_cartanP_le (h𝔞 : θ.IsMaximalAbelianInP 𝔞)
    (h𝔟 : θ.IsMaximalAbelianInP 𝔟) (hH𝔟 : H ∈ 𝔟)
    (hH : LinearMap.ker (ad R L H) ⊓ θ.cartanP ≤ 𝔞) : 𝔟 = 𝔞 := by
  have h𝔟𝔞 : 𝔟 ≤ 𝔞 :=
    (le_ker_ad_inf_cartanP h𝔟.le_cartanP (fun _ hx _ hy ↦ h𝔟.lie_eq_zero hx hy) hH𝔟).trans hH
  exact le_antisymm h𝔟𝔞
    ((isMaximalAbelianInP_iff_isMaximalAbelianIn.mp h𝔟).le_of_ge h𝔞.le_cartanP
      (fun _ hx _ hy ↦ h𝔞.lie_eq_zero hx hy) h𝔟𝔞)

variable {L' : Type*} [LieRing L'] [LieAlgebra R L'] in
/-- **Conjugating maximal abelian subspaces through a regular element.** Let `𝔞` be a maximal
abelian subspace of `𝔭` and `H` an element whose centralizer `Z_𝔭(H)` lies in `𝔞`. If an
isomorphism `e` carries `H` into a maximal abelian subspace `𝔟` of the `-1`-eigenspace of
`e ∘ θ ∘ e⁻¹`, then `e` carries `𝔞` onto `𝔟`. For an automorphism `e` commuting with `θ` this
says that `e 𝔞 = 𝔟` as soon as `e H ∈ 𝔟`. -/
theorem IsMaximalAbelianInP.map_eq_of_apply_mem (h𝔞 : θ.IsMaximalAbelianInP 𝔞)
    (hH : LinearMap.ker (ad R L H) ⊓ θ.cartanP ≤ 𝔞) (e : L ≃ₗ⁅R⁆ L') {𝔟 : Submodule R L'}
    (h𝔟 : (e.conj θ).IsMaximalAbelianInP 𝔟) (he : e H ∈ 𝔟) :
    𝔞.map (e.toLinearEquiv : L →ₗ[R] L') = 𝔟 := by
  refine ((h𝔞.map e).eq_of_ker_ad_inf_cartanP_le h𝔟 he ?_).symm
  rw [e.ker_ad_apply, cartanP_conj, ← map_inf _ e.toLinearEquiv.injective]
  exact map_mono hH

end Centralizer

/-- The zero subspace is maximal abelian in `𝔭` exactly when `𝔭 = 0`. -/
theorem isMaximalAbelianInP_bot_iff : θ.IsMaximalAbelianInP ⊥ ↔ θ.cartanP = ⊥ := by
  refine ⟨fun h ↦ by simpa using h.restrictedRootSpace_zero_inf_cartanP, fun h ↦ ?_⟩
  exact isMaximalAbelianInP_iff_isMaximalAbelianIn.mpr <| .mk bot_le (by simp)
    fun _ h𝔟 _ _ ↦ h ▸ h𝔟

variable (θ) in
/-- Every abelian subspace of `𝔭` lies in a maximal one, by Zorn's lemma. -/
theorem exists_isMaximalAbelianInP_ge {𝔟 : Submodule R L} (h𝔟 : 𝔟 ≤ θ.cartanP)
    (hab : ∀ x ∈ 𝔟, ∀ y ∈ 𝔟, ⁅x, y⁆ = 0) : ∃ 𝔞, 𝔟 ≤ 𝔞 ∧ θ.IsMaximalAbelianInP 𝔞 :=
  (exists_isMaximalAbelianIn_ge h𝔟 hab).imp
    fun _ h ↦ ⟨h.1, isMaximalAbelianInP_iff_isMaximalAbelianIn.mpr h.2⟩

/-- Every element of `𝔭` lies in a maximal abelian subspace of `𝔭`. -/
theorem exists_isMaximalAbelianInP_mem (hx : x ∈ θ.cartanP) :
    ∃ 𝔞, θ.IsMaximalAbelianInP 𝔞 ∧ x ∈ 𝔞 :=
  (exists_isMaximalAbelianIn_mem hx).imp
    fun _ h ↦ ⟨isMaximalAbelianInP_iff_isMaximalAbelianIn.mpr h.1, h.2⟩

/-- `𝔭` has a maximal abelian subspace. -/
theorem exists_isMaximalAbelianInP (θ : L ≃ₗ⁅R⁆ L) : ∃ 𝔞, θ.IsMaximalAbelianInP 𝔞 :=
  (exists_isMaximalAbelianInP_mem (zero_mem θ.cartanP)).imp fun _ h ↦ h.1

end LieEquiv
