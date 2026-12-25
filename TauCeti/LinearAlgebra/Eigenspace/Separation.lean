/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import TauCeti.LinearAlgebra.Eigenspace.Involution

/-!
# Separating eigenspace summands

Fix an endomorphism `A` and an exponent `n : ℕ∞`. Suppose `p` is a sum `⨆ j ∈ s, W j` of
subspaces with each `W j` contained in the generalized eigenspace `A.genEigenspace (g j) n`, and
suppose the scalar `g k` of one distinguished summand is attained by no other. Then that summand is
*exactly* the part of `p` lying in `A.genEigenspace (g k) n`: over a domain, and for a torsion-free
module, generalized eigenspaces of a fixed exponent for distinct scalars are independent. For
`n = 1` the summands are subspaces on which `A` acts by the scalars `g j`, and the summand is cut
out by the `g k`-eigenspace; for `n = ⊤` the summands lie in maximal generalized eigenspaces. This
is how a weight space is recovered from an eigenspace of a single operator once a decomposition
separating the weights is available.

The two `pow_sub_smul_one` lemmas serve the situation where the ambient subspace is an arbitrary
`f`-invariant submodule `N` rather than a sum of the summands. If `u + w ∈ N`, where `f u = ν • u`
and `(f - μ • 1) ^ k` kills `w`, then applying `(f - μ • 1) ^ k` stays inside `N` and leaves
`(ν - μ) ^ k • u`; so `u ∈ N` as soon as `ν - μ` is a unit. Over a field, the same holds for any
finite sum of generalized eigenvectors for distinct eigenvalues lying in `N`: each of them lies in
`N` (`Submodule.mem_of_sum_mem_maxGenEigenspace`). Indeed, the quotient map onto `V ⧸ N` sends
generalized eigenvectors of `f` to generalized eigenvectors of the endomorphism `f` induces on the
quotient, and generalized eigenspaces for distinct eigenvalues are independent
(`Module.End.independent_maxGenEigenspace`). No finiteness of the dimension is assumed, unlike
Mathlib's `Submodule.inf_iSup_genEigenspace`, so the statement applies to polynomial rings and
their ideals, on which a derivation acts with infinite-dimensional generalized eigenspaces.

## Main results

* `Module.End.pow_sub_smul_one_mem`: a submodule stable under `f` is stable under every power of
  `f - μ • 1`.
* `Module.End.pow_sub_smul_one_apply_of_apply_eq_smul`: an eigenvector of `f` of eigenvalue `ν` is
  scaled by `(ν - μ) ^ k` under `(f - μ • 1) ^ k`.
* `Submodule.mem_of_sum_mem_maxGenEigenspace`: over a field, an `f`-invariant submodule contains
  every component of a sum of generalized eigenvectors of `f`, for distinct eigenvalues, lying in
  it.
* `Module.End.biSup_inf_genEigenspace_eq_of_mem`: a summand whose scalar is attained only by
  itself is cut out of the sum by the corresponding generalized eigenspace.
* `Module.End.inf_eigenspace_eq_bot_of_forall_apply_eq_zero`: a subspace killed by `f` meets the
  eigenspaces of `f` for nonzero scalars trivially.
* `Module.End.inf_eigenspace_eq_span_singleton`: if `f` maps `p` into the span of two eigenvectors
  `u ∈ p` and `v` of distinct eigenvalues `μ ≠ 0` and `ν`, then `p` meets the eigenspace of `f` at
  `μ` in the line of `u`.
* `Module.End.genEigenspace_eq_of_iSup_eq_top` and
  `Module.End.maxGenEigenspace_eq_bot_of_iSup_eq_top`: if the summands span the whole space,
  every distinct-scalar summand is a generalized eigenspace and every scalar outside their range
  has trivial maximal generalized eigenspace.
* `Module.End.eq_zero_of_apply_eq_smul_of_span_eq_top`: an eigenvector whose eigenvalue does not
  occur in a spanning family of eigenvectors is zero.
* `Module.End.mem_of_hasEigenvalue_of_iSup_maxGenEigenspace_eq_top`: if the maximal generalized
  eigenspaces for the scalars in a set span, every eigenvalue lies in that set.
* `TauCeti.isCompl_eigenspace_one_neg_one`: the `1`- and `-1`-eigenspaces of an involution are
  complementary over a commutative ring in which `2` is a unit.
* `TauCeti.two_smul_mem_eigenspace_one_sup_eigenspace_neg_one`: over any commutative ring, their
  sum contains twice every vector.
-/

public section

universe u v w

variable {K : Type u} {V : Type v} [CommRing K] [AddCommGroup V] [Module K V]

/-- A submodule stable under an endomorphism `f` is stable under every power of `f - μ • 1`. -/
theorem Module.End.pow_sub_smul_one_mem {f : Module.End K V} {P : Submodule K V}
    (hP : ∀ m ∈ P, f m ∈ P) (μ : K) (k : ℕ) :
    ∀ m ∈ P, ((f - μ • (1 : Module.End K V)) ^ k) m ∈ P := by
  intro m hm
  rw [FunLike.coe_pow_eq_iterate]
  have hmaps : Set.MapsTo (f - μ • (1 : Module.End K V)) P P :=
    fun x hx => P.sub_mem (hP x hx) (P.smul_mem μ hx)
  exact hmaps.iterate k hm

/-- An eigenvector of `f` with eigenvalue `ν` is an eigenvector of every power of `f - μ • 1`, with
eigenvalue `(ν - μ) ^ k`. -/
theorem Module.End.pow_sub_smul_one_apply_of_apply_eq_smul {f : Module.End K V} {μ ν : K} {v : V}
    (hv : f v = ν • v) (k : ℕ) :
    ((f - μ • (1 : Module.End K V)) ^ k) v = (ν - μ) ^ k • v := by
  simpa using Module.End.aeval_apply_of_mem_apply_eq_smul (p := Polynomial.X ^ k)
    (by simp [hv, sub_smul] : (f - μ • (1 : Module.End K V)) v = (ν - μ) • v)

namespace TauCeti

open Module

/-- The `±1` eigenspaces of an involutive endomorphism of a module over a commutative ring in
which `2` is a unit are complementary. -/
theorem isCompl_eigenspace_one_neg_one (h2 : IsUnit (2 : K)) {T : Module.End K V}
    (hT : Function.Involutive T) :
    IsCompl (T.eigenspace 1) (T.eigenspace (-1)) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx hx'
    rw [Module.End.mem_eigenspace_iff, one_smul] at hx
    rw [Module.End.mem_eigenspace_iff, neg_one_smul] at hx'
    have hxx : x = -x := hx.symm.trans hx'
    have h2x : (2 : K) • x = 0 := by
      rw [two_smul]
      calc x + x = x + -x := by rw [← hxx]
        _ = 0 := add_neg_cancel x
    exact h2.smul_eq_zero.mp h2x
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    let := h2.invertible
    exact Submodule.mem_sup.mpr
      ⟨_, (Module.End.eigenProjOfInvolutive hT (one_mul 1) x).property, _,
        (Module.End.eigenProjOfInvolutive hT ((neg_mul_neg (1 : K) 1).trans
            (one_mul 1)) x).property,
        Module.End.eigenProjOfInvolutive_add_eigenProjOfInvolutive_neg hT _ _ x⟩

/-- Over any commutative ring, twice every vector lies in the sum of the `±1` eigenspaces of an
involutive endomorphism `T`: `2 x = (x + T x) + (x - T x)`. So the quotient by the sum of the two
eigenspaces is killed by `2`; it can be nonzero when `2` is not a unit, as for the swap of the two
coordinates of `ℤ²`, whose eigenspaces span the pairs of coordinates of equal parity. -/
theorem two_smul_mem_eigenspace_one_sup_eigenspace_neg_one {T : Module.End K V}
    (hT : Function.Involutive T) (x : V) :
    (2 : K) • x ∈ T.eigenspace 1 ⊔ T.eigenspace (-1) := by
  refine Submodule.mem_sup.mpr ⟨x + T x, ?_, x - T x, ?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff, one_smul, map_add, hT x, add_comm]
  · rw [Module.End.mem_eigenspace_iff, neg_one_smul, map_sub, hT x, neg_sub]
  · rw [two_smul]
    abel

end TauCeti

namespace Module.End

variable [IsDomain K] [Module.IsTorsionFree K V]

/-- **Separated summands are cut out by their generalized eigenspaces.** Fix an exponent
`n : ℕ∞`. If every `W j`, for `j` in a set `s`, lies in the generalized eigenspace
`A.genEigenspace (g j) n`, and if the scalar `g k` of a distinguished index `k ∈ s` is attained by
no other index of `s`, then meeting the sum `⨆ j ∈ s, W j` with `A.genEigenspace (g k) n` returns
`W k` exactly: an element of the sum that lies in `A.genEigenspace (g k) n` already lies in `W k`.
For `n = 1` the hypotheses say that `A` acts on each `W j` as multiplication by `g j`, and the
conclusion is about the `g k`-eigenspace. -/
theorem biSup_inf_genEigenspace_eq_of_mem {ι : Type w} (A : Module.End K V)
    (W : ι → Submodule K V) (g : ι → K) {n : ℕ∞} {s : Set ι}
    (hW : ∀ j, j ∈ s → W j ≤ A.genEigenspace (g j) n) {k : ι} (hk : k ∈ s)
    (hg : ∀ j ∈ s, j ≠ k → g j ≠ g k) :
    (⨆ j ∈ s, W j) ⊓ A.genEigenspace (g k) n = W k := by
  have hsplit : (⨆ j ∈ s, W j) = W k ⊔ ⨆ j ∈ s \ {k}, W j := by
    conv_lhs => rw [← Set.insert_sdiff_self_of_mem hk]
    rw [iSup_insert]
  have hle : (⨆ j ∈ s \ {k}, W j) ≤ ⨆ c ≠ g k, A.genEigenspace c n := by
    refine iSup₂_le fun j hj ↦ (hW j hj.1).trans ?_
    exact le_iSup₂ (f := fun (c : K) (_ : c ≠ g k) ↦ A.genEigenspace c n) (g j) (hg j hj.1 hj.2)
  have hdisj : Disjoint (⨆ j ∈ s \ {k}, W j) (A.genEigenspace (g k) n) :=
    ((A.independent_genEigenspace n (g k)).mono_right hle).symm
  rw [hsplit, sup_inf_assoc_of_le _ (hW k hk), disjoint_iff.mp hdisj, sup_bot_eq]

/-- **Summands of a spanning family with distinct scalars are generalized eigenspaces.** Fix an
exponent `n : ℕ∞`. If the `W j` span `V`, every `W j` lies in the generalized eigenspace
`A.genEigenspace (g j) n`, and `g` is injective, then `A.genEigenspace (g k) n` is exactly `W k`.
For `n = 1` this says that the `g k`-eigenspace of `A` is `W k`. -/
theorem genEigenspace_eq_of_iSup_eq_top {ι : Type w} (A : Module.End K V)
    {W : ι → Submodule K V} {g : ι → K} {n : ℕ∞} (hW : ∀ j, W j ≤ A.genEigenspace (g j) n)
    (htop : ⨆ j, W j = ⊤) (hg : Function.Injective g) (k : ι) :
    A.genEigenspace (g k) n = W k :=
  (congrFun (((A.independent_genEigenspace n).comp hg).le_iff_eq_of_iSup_eq_top htop |>.mp hW)
    k).symm

/-- **Scalars outside a spanning family of generalized eigenspaces have trivial maximal
generalized eigenspace.** If the `W j` span `V` and every `W j` lies in the maximal generalized
eigenspace `A.maxGenEigenspace (g j)`, then `A.maxGenEigenspace μ = ⊥` for every scalar `μ` not
attained on any nonzero summand `W j`. -/
theorem maxGenEigenspace_eq_bot_of_iSup_eq_top {ι : Type w} (A : Module.End K V)
    {W : ι → Submodule K V} {g : ι → K} (hW : ∀ j, W j ≤ A.maxGenEigenspace (g j))
    (htop : ⨆ j, W j = ⊤) {μ : K} (hμ : ∀ j, W j ≠ ⊥ → g j ≠ μ) :
    A.maxGenEigenspace μ = ⊥ := by
  have hle : ⊤ ≤ ⨆ (c : K) (_ : c ≠ μ), A.maxGenEigenspace c := by
    refine htop ▸ iSup_le fun j ↦ ?_
    by_cases hbot : W j = ⊥
    · simp [hbot]
    · exact (hW j).trans (le_iSup₂_of_le (g j) (hμ j hbot) le_rfl)
  exact disjoint_top.mp ((A.independent_maxGenEigenspace μ).mono_right hle)

/-- **An eigenvector whose eigenvalue misses a spanning family of eigenvectors is zero.** If
`V` is spanned by vectors `b j` satisfying `A (b j) = g j • b j`, then any vector `v` with
`A v = μ • v` and `∀ j, b j ≠ 0 → g j ≠ μ` vanishes. -/
theorem eq_zero_of_apply_eq_smul_of_span_eq_top {ι : Type w} (A : Module.End K V)
    {b : ι → V} (hspan : Submodule.span K (Set.range b) = ⊤) {g : ι → K}
    (hb : ∀ j, A (b j) = g j • b j) {μ : K} {v : V}
    (hv : A v = μ • v) (hμ : ∀ j, b j ≠ 0 → g j ≠ μ) : v = 0 := by
  have hbot : A.maxGenEigenspace μ = ⊥ :=
    A.maxGenEigenspace_eq_bot_of_iSup_eq_top (W := fun j ↦ Submodule.span K {b j})
      (fun j ↦ (Submodule.span_singleton_le_iff_mem _ _).mpr
        (eigenspace_le_maxGenEigenspace (mem_eigenspace_iff.mpr (hb j))))
      (by rwa [← Submodule.span_range_eq_iSup])
      (fun j hj ↦ hμ j fun h0 ↦ hj (by simp [h0]))
  simpa [hbot] using eigenspace_le_maxGenEigenspace (mem_eigenspace_iff.mpr hv)

/-- **Eigenvalues of a spanning sum of generalized eigenspaces.** If the maximal generalized
eigenspaces of `f` for the scalars in a set `S` span `V`, then every eigenvalue of `f` lies in `S`:
an eigenvector for a scalar outside `S` would be independent of all of them. -/
theorem mem_of_hasEigenvalue_of_iSup_maxGenEigenspace_eq_top (f : Module.End K V) {S : Set K}
    (hS : ⨆ μ ∈ S, f.maxGenEigenspace μ = ⊤) {ν : K} (hν : f.HasEigenvalue ν) : ν ∈ S := by
  obtain ⟨z, hz⟩ := hν.exists_hasEigenvector
  by_contra hνS
  have hle : ⨆ μ ∈ S, f.maxGenEigenspace μ ≤ ⨆ (μ) (_ : μ ≠ ν), f.maxGenEigenspace μ :=
    iSup₂_le fun μ hμ ↦ le_iSup₂_of_le μ (by rintro rfl; exact hνS hμ) le_rfl
  rw [hS, top_le_iff] at hle
  refine hz.2 (Submodule.disjoint_def.mp (f.independent_maxGenEigenspace ν) z
    (f.eigenspace_le_maxGenEigenspace hz.1) ?_)
  exact hle ▸ Submodule.mem_top

/-- A subspace killed by `f` meets every eigenspace of `f` for a nonzero scalar trivially. -/
theorem inf_eigenspace_eq_bot_of_forall_apply_eq_zero {f : Module.End K V} {p : Submodule K V}
    {μ : K} (hμ : μ ≠ 0) (hp : ∀ x ∈ p, f x = 0) : p ⊓ f.eigenspace μ = ⊥ :=
  ((f.disjoint_genEigenspace hμ.symm 1 1).mono_left fun x hx ↦
    mem_eigenspace_iff.mpr (by rw [hp x hx, zero_smul])).eq_bot

/-- **An eigenspace on a subspace mapped into a plane of eigenvectors.** Let `u ∈ p` and `v` be
eigenvectors of `f` for distinct scalars `μ` and `ν`, with `μ ≠ 0`. If `f` maps `p` into the span of
`u` and `v`, then the vectors of `p` in the eigenspace of `f` at `μ` are the multiples of `u`. -/
theorem inf_eigenspace_eq_span_singleton {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {f : Module.End K V} {p : Submodule K V} {u v : V} {μ ν : K} (hμ : μ ≠ 0) (hμν : ν ≠ μ)
    (hup : u ∈ p) (hu : f u = μ • u) (hv : f v = ν • v)
    (hp : ∀ x ∈ p, f x ∈ Submodule.span K {u, v}) :
    p ⊓ f.eigenspace μ = Submodule.span K {u} := by
  refine le_antisymm (fun x hx ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr
    ⟨hup, mem_eigenspace_iff.mpr hu⟩)
  obtain ⟨hxp, hxμ⟩ := Submodule.mem_inf.mp hx
  have hfx := mem_eigenspace_iff.mp hxμ
  -- `μ x = f x = a u + b v`, and applying `f - μ` gives `(ν - μ) b v = 0`.
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp (hp x hxp)
  rw [hfx] at hab
  have h := congrArg f hab
  rw [map_add, map_smul, map_smul, map_smul, hu, hv, hfx, ← hab] at h
  have hbv : (ν - μ) • b • v = 0 := by linear_combination (norm := module) h
  rw [(smul_eq_zero.mp hbv).resolve_left (sub_ne_zero.mpr hμν), add_zero] at hab
  exact Submodule.mem_span_singleton.mpr ⟨μ⁻¹ * a, by rw [mul_smul, hab, inv_smul_smul₀ hμ]⟩

end Module.End

section Field

variable {k : Type*} [Field k] [Module k V]

/-- **An invariant submodule contains the components of its sums of generalized eigenvectors.**
Let `p` be mapped into itself by an endomorphism `f` of a vector space. If a finite sum
`∑ j ∈ s, x j`, with each `x j` a generalized eigenvector of `f` for the eigenvalue `g j` and the
`g j` pairwise distinct, lies in `p`, then so does every `x j`. -/
theorem Submodule.mem_of_sum_mem_maxGenEigenspace {ι : Type*} (p : Submodule k V)
    {f : Module.End k V} (hp : ∀ x ∈ p, f x ∈ p) {g : ι → k} {s : Finset ι}
    (hg : Set.InjOn g s) {x : ι → V} (hx : ∀ j ∈ s, x j ∈ f.maxGenEigenspace (g j))
    (hs : ∑ j ∈ s, x j ∈ p) {j : ι} (hj : j ∈ s) : x j ∈ p := by
  have hle : p ≤ p.comap f := fun x hx ↦ hp x hx
  let F : Module.End k (V ⧸ p) := p.mapQ p f hle
  rw [← Submodule.Quotient.mk_eq_zero]
  refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
    (F.independent_maxGenEigenspace.comp (f := fun i : s ↦ g i)
      fun a b h ↦ Subtype.ext (hg a.property b.property h))
    s.attach (fun i ↦ p.mkQ (x i)) (fun i _ ↦ ?_) ?_ ⟨j, hj⟩ (s.mem_attach _)
  · exact Module.End.mapsTo_genEigenspace_of_comp p.mkQ (p.mapQ_mkQ p f) (g i) ⊤ (hx i i.property)
  · rw [← map_sum, Finset.sum_attach s x, mkQ_apply, Quotient.mk_eq_zero]
    exact hs

end Field
