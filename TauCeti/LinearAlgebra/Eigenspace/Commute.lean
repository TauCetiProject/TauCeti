/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import TauCeti.LinearAlgebra.Submodule.Independent

/-!
# Eigenspaces of commuting endomorphisms

An endomorphism `g` commuting with `f` commutes with every polynomial `p(f)`, so it preserves the
generalized eigenspaces of `p(f)`. Taking `g = f` shows that `f` preserves them too. This is the
commuting analogue of `Module.End.mapsTo_genEigenspace_neg_of_anticommute`.

Generalized eigenvalues of commuting endomorphisms multiply: a common generalized eigenvector of
`f` and `g`, for the eigenvalues `μ` and `ν`, is a generalized eigenvector of `f * g` for `μ * ν`.
This is the multiplicative counterpart of Mathlib's `Module.End.genEigenspace_inf_le_add`. As
there, it shows that an eigenvalue function with a nonzero simultaneous generalized eigenspace
respects multiplication, and also the unit, of the family it is attached to.

## Main declarations

* `Commute.maxGenEigenspace_mul`: multiplying by a commuting endomorphism `g`
  with `g.maxGenEigenspace 1 = ⊤` preserves every maximal generalized eigenspace.
* `Module.End.mapsTo_genEigenspace_aeval_of_comm`: an endomorphism commuting with `f`
  preserves the generalized eigenspaces of `p(f)`.
* `Module.End.genEigenspace_inf_le_mul`: generalized eigenvalues of commuting endomorphisms
  multiply.
* `Module.End.eigenspace_inf_le_mul`: eigenvalues of arbitrary endomorphisms multiply on common
  eigenvectors.
* `Commute.iSup_iSup_genEigenspace_inf_eq_top`: over a domain, if the generalized eigenspaces of
  each of two commuting endomorphisms of a torsion-free module span, so do their pairwise
  intersections.
* `Module.End.map_mul_of_iInf_genEigenspace_ne_bot_of_commute`,
  `Module.End.map_one_of_iInf_genEigenspace_ne_bot`: an eigenvalue function with a nonzero
  simultaneous generalized eigenspace is multiplicative and unital.
* `Module.End.HasEigenvalue.exists_eigenspace_inf_ne_bot_of_commute`: over an algebraically closed
  field, a nonzero finite-dimensional eigenspace of the product `f * g` of two commuting
  endomorphisms contains a common eigenvector of `f` and `g`.
* `Module.End.HasEigenvalue.exists_mul_eq_of_commute`: over an algebraically closed field, every
  eigenvalue of the product `f * g` of two commuting endomorphisms of a finite-dimensional space is
  the product of an eigenvalue of `f` and one of `g`.
-/

public section

open Polynomial

namespace Module.End

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- An endomorphism `g` commuting with `f` preserves the generalized eigenspaces of `p(f)`, for
every polynomial `p`. -/
theorem mapsTo_genEigenspace_aeval_of_comm {f g : End R M} (h : Commute f g) (p : R[X])
    (μ : R) (k : ℕ∞) :
    Set.MapsTo g ((aeval f p).genEigenspace μ k) ((aeval f p).genEigenspace μ k) :=
  mapsTo_genEigenspace_of_comm
    (Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton R f)
      h.symm).symm μ k

/-- Multiplying a shifted endomorphism by a commuting factor preserves the bound on the
power killing each generalized eigenvector. -/
theorem _root_.Commute.genEigenspace_le_sub_smul_mul {f g : End R M} (h : Commute f g)
    (μ : R) (k : ℕ∞) :
    f.genEigenspace μ k ≤ ((f - μ • 1) * g).genEigenspace 0 k := by
  have hfμ := h.sub_left ((Commute.one_left g).smul_left μ)
  intro m hm
  simp only [mem_genEigenspace, zero_smul, sub_zero, LinearMap.mem_ker] at hm ⊢
  obtain ⟨j, hjk, hj⟩ := hm
  exact ⟨j, hjk, by rw [hfμ.mul_pow, (hfμ.pow_pow j j).eq, mul_apply_eq_comp, hj, map_zero]⟩

/-- **Generalized eigenvalues of commuting endomorphisms multiply.** A common generalized
eigenvector of commuting `f` and `g`, for the eigenvalues `μ` and `ν` and with exponents `k` and
`l`, is a generalized eigenvector of `f * g` for `μ * ν`, with exponent `k + l`. -/
theorem genEigenspace_inf_le_mul (f g : End R M) (μ ν : R) (k l : ℕ∞) (h : Commute f g) :
    f.genEigenspace μ k ⊓ g.genEigenspace ν l ≤ (f * g).genEigenspace (μ * ν) (k + l) := by
  -- Write `f * g = (f - μ • 1) * g + μ • g`, a sum of commuting endomorphisms for which the
  -- vector is a generalized eigenvector with eigenvalues `0` and `μ * ν` respectively.
  have hfμ : Commute (f - μ • 1) g := h.sub_left ((Commute.one_left g).smul_left μ)
  have hP := h.genEigenspace_le_sub_smul_mul μ k
  have hfg : f * g = (f - μ • 1) * g + μ • g := by
    rw [sub_mul, smul_mul_assoc, one_mul, sub_add_cancel]
  have hcomm : Commute ((f - μ • 1) * g) (μ • g) :=
    (hfμ.mul_left (Commute.refl g)).smul_right μ
  rw [hfg]
  simpa only [zero_add] using (inf_le_inf hP (genEigenspace_le_smul g ν μ l)).trans
    (genEigenspace_inf_le_add _ _ 0 (μ * ν) k l hcomm)

/-- **Eigenvalues multiply.** A common eigenvector of `f` and `g`, for the eigenvalues `μ` and `ν`,
is an eigenvector of `f * g` for `μ * ν`. Here `f` and `g` need not commute. -/
theorem eigenspace_inf_le_mul (f g : End R M) (μ ν : R) :
    f.eigenspace μ ⊓ g.eigenspace ν ≤ (f * g).eigenspace (μ * ν) := fun x hx ↦ by
  rw [Submodule.mem_inf, mem_eigenspace_iff, mem_eigenspace_iff] at hx
  rw [mem_eigenspace_iff, mul_apply_eq_comp, hx.2, map_smul, hx.1, smul_smul, mul_comm]

/-- Multiplication by a commuting, locally unipotent endomorphism preserves all maximal
generalized eigenspaces. -/
theorem _root_.Commute.maxGenEigenspace_mul {f g : End R M} (h : Commute f g)
    (hg : g.maxGenEigenspace 1 = ⊤) (μ : R) :
    (f * g).maxGenEigenspace μ = f.maxGenEigenspace μ := by
  rw [maxGenEigenspace] at hg
  refine le_antisymm ?_ (by
    simpa [hg, maxGenEigenspace] using genEigenspace_inf_le_mul f g μ 1 ⊤ ⊤ h)
  -- Recover f by adding the locally nilpotent correction f * (1 - g).
  have hc : Commute (f * g) (f - f * g) :=
    ((Commute.refl f).mul_left h.symm).sub_right (Commute.refl _)
  have hz : (f - f * g).genEigenspace 0 ⊤ = ⊤ := by
    have hsub : (g - 1) * (-f) = f - f * g := by
      rw [mul_neg, sub_mul, one_mul, neg_sub, h.eq]
    simpa only [hg, one_smul, hsub, top_le_iff] using
      h.symm.neg_right.genEigenspace_le_sub_smul_mul 1 ⊤
  simpa [maxGenEigenspace, hz] using genEigenspace_inf_le_add _ _ μ 0 ⊤ ⊤ hc

variable [IsDomain R] [IsTorsionFree R M]

/-- Let `f` and `g` be commuting endomorphisms of a torsion-free module over a domain. If the
generalized eigenspaces of `f` with exponent `k` span, and those of `g` with exponent `l` span, then
so do the intersections of one of the former and one of the latter. For `k = l = 1` these are the
eigenspaces, for `k = l = ⊤` the maximal generalized eigenspaces. For the maximal generalized
eigenspaces of a family of commuting endomorphisms of a finite-dimensional space see Mathlib's
`Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute`. -/
theorem _root_.Commute.iSup_iSup_genEigenspace_inf_eq_top {f g : End R M} (h : Commute f g)
    {k l : ℕ∞} (hf : ⨆ μ, f.genEigenspace μ k = ⊤) (hg : ⨆ ν, g.genEigenspace ν l = ⊤) :
    ⨆ μ, ⨆ ν, f.genEigenspace μ k ⊓ g.genEigenspace ν l = ⊤ := by
  refine eq_top_iff.mpr (hf.ge.trans (iSup_mono fun μ v hv ↦ ?_))
  obtain ⟨n, hn, hv⟩ := mem_genEigenspace.mp hv
  -- `(f - μ) ^ n` preserves the independent generalized eigenspaces of `g`, so its kernel is
  -- spanned by its intersections with them.
  have hc : Commute g ((f - μ • 1) ^ n) :=
    (h.symm.sub_right ((Commute.one_right g).smul_right μ)).pow_right n
  rw [LinearMap.ker_eq_iSup_inf_of_map_le _ hg (g.independent_genEigenspace l) fun ν ↦
    Submodule.map_le_iff_le_comap.mpr (mapsTo_genEigenspace_of_comm hc ν l)] at hv
  have hle : LinearMap.ker ((f - μ • 1) ^ n) ≤ f.genEigenspace μ k := fun x hx ↦
    mem_genEigenspace.mpr ⟨n, hn, hx⟩
  exact iSup_mono (f := fun ν ↦ _ ⊓ g.genEigenspace ν l) (fun _ ↦ inf_le_inf_right _ hle) hv

/-- If the simultaneous generalized eigenspace of a family of commuting endomorphisms, indexed
multiplicatively, is nonzero, then the eigenvalue function is multiplicative. This is the
multiplicative counterpart of `Module.End.map_add_of_iInf_genEigenspace_ne_bot_of_commute`. -/
lemma map_mul_of_iInf_genEigenspace_ne_bot_of_commute
    {L F : Type*} [Mul L] [FunLike F L (End R M)] [MulHomClass F L (End R M)] (f : F)
    (μ : L → R) (k : ℕ∞) (h_ne : ⨅ x, (f x).genEigenspace (μ x) k ≠ ⊥)
    (h : ∀ x y, Commute (f x) (f y)) (x y : L) :
    μ (x * y) = μ x * μ y := by
  by_contra contra
  let g : L → Submodule R M := fun x ↦ (f x).genEigenspace (μ x) k
  have : ⨅ x, g x ≤ (g x ⊓ g y) ⊓ g (x * y) :=
    le_inf_iff.mpr ⟨le_inf_iff.mpr ⟨iInf_le g x, iInf_le g y⟩, iInf_le g (x * y)⟩
  refine h_ne <| eq_bot_iff.mpr (le_trans this (disjoint_iff_inf_le.mp ?_))
  apply Disjoint.mono_left (genEigenspace_inf_le_mul (f x) (f y) (μ x) (μ y) k k (h x y))
  simp only [g, map_mul]
  exact disjoint_genEigenspace (f x * f y) (Ne.symm contra) _ k

/-- If the simultaneous generalized eigenspace of a family of endomorphisms whose unit index
acts as the identity is nonzero, then the eigenvalue function takes the value `1` there. -/
lemma map_one_of_iInf_genEigenspace_ne_bot
    {L F : Type*} [One L] [FunLike F L (End R M)] [OneHomClass F L (End R M)] (f : F)
    (μ : L → R) (k : ℕ∞) (h_ne : ⨅ x, (f x).genEigenspace (μ x) k ≠ ⊥) :
    μ 1 = 1 := by
  by_contra contra
  have htop : (1 : End R M).genEigenspace 1 1 = ⊤ := eq_top_iff.mpr fun m _ ↦ by simp
  have hbot := disjoint_genEigenspace (1 : End R M) contra k 1
  rw [htop, disjoint_top] at hbot
  exact h_ne <| eq_bot_iff.mpr <| (iInf_le _ 1).trans <| by simp [hbot]

/-- Over an algebraically closed field, a nonzero finite-dimensional eigenspace of the product of
two commuting endomorphisms contains a common eigenvector of the two. The space itself may be
infinite-dimensional. -/
theorem HasEigenvalue.exists_eigenspace_inf_ne_bot_of_commute {K V : Type*} [Field K]
    [IsAlgClosed K] [AddCommGroup V] [Module K V] {f g : End K V} (h : Commute f g) {γ : K}
    [FiniteDimensional K ((f * g).eigenspace γ)] (hγ : (f * g).HasEigenvalue γ) :
    ∃ α β, α * β = γ ∧ f.eigenspace α ⊓ g.eigenspace β ≠ ⊥ := by
  -- Take an eigenvector of `f` in `E = (f * g).eigenspace γ`, then one of `g` in the
  -- intersection of `E` with the eigenspace of `f`. The general theorem on joint eigenvectors in
  -- `JointEigenvector/Exists.lean` cannot be used, because that file imports this one indirectly.
  have : Nontrivial ((f * g).eigenspace γ) := Submodule.nontrivial_iff_ne_bot.mpr hγ
  have hfE : ∀ x ∈ (f * g).eigenspace γ, f x ∈ (f * g).eigenspace γ :=
    mapsTo_genEigenspace_of_comm ((Commute.refl f).mul_left h.symm) γ 1
  obtain ⟨α, hα⟩ := exists_eigenvalue (f.restrict hfE)
  obtain ⟨v, hv⟩ := hα.exists_hasEigenvector
  have hfv : f v = α • (v : V) := by
    rw [← Submodule.coe_smul, ← hv.apply_eq_smul, LinearMap.coe_restrict_apply]
  let F := (f * g).eigenspace γ ⊓ f.eigenspace α
  have : Nontrivial F := (Submodule.nontrivial_iff_ne_bot).2 <| (Submodule.ne_bot_iff _).2
    ⟨v, ⟨v.property, mem_eigenspace_iff.mpr hfv⟩,
      fun h0 ↦ hv.2 (Subtype.ext h0)⟩
  have : FiniteDimensional K F := Submodule.finiteDimensional_inf_left _ _
  have hgF : ∀ x ∈ F, g x ∈ F := fun x hx ↦
    ⟨mapsTo_genEigenspace_of_comm (h.mul_left (.refl g)) γ 1 hx.1,
      mapsTo_genEigenspace_of_comm h α 1 hx.2⟩
  obtain ⟨β, hβ⟩ := exists_eigenvalue (g.restrict hgF)
  obtain ⟨w, hw⟩ := hβ.exists_hasEigenvector
  have hw0 : (w : V) ≠ 0 := fun h0 ↦ hw.2 (Subtype.ext h0)
  have hgw : g w = β • (w : V) := by
    rw [← Submodule.coe_smul, ← hw.apply_eq_smul, LinearMap.coe_restrict_apply]
  have hwfg : (w : V) ∈ f.eigenspace α ⊓ g.eigenspace β :=
    ⟨w.property.2, mem_eigenspace_iff.mpr hgw⟩
  exact ⟨α, β, smul_left_injective K hw0 <|
    (mem_eigenspace_iff.mp (eigenspace_inf_le_mul f g α β hwfg)).symm.trans
      (mem_eigenspace_iff.mp w.property.1), (Submodule.ne_bot_iff _).2 ⟨w, hwfg, hw0⟩⟩

/-- Over an algebraically closed field, every eigenvalue of the product of two commuting
endomorphisms of a finite-dimensional space is the product of an eigenvalue of each of them. -/
theorem HasEigenvalue.exists_mul_eq_of_commute {K V : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {f g : End K V} (h : Commute f g) {γ : K}
    (hγ : (f * g).HasEigenvalue γ) :
    ∃ α β, f.HasEigenvalue α ∧ g.HasEigenvalue β ∧ α * β = γ := by
  obtain ⟨α, β, hαβ, hne⟩ := hγ.exists_eigenspace_inf_ne_bot_of_commute h
  exact ⟨α, β, ne_bot_of_le_ne_bot hne inf_le_left, ne_bot_of_le_ne_bot hne inf_le_right, hαβ⟩

end Module.End
