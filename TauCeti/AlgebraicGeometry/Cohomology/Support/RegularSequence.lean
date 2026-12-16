/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Support.BasicOpen
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
public import TauCeti.Topology.Sheaves.LocalCohomology.Basic
public import Mathlib.RingTheory.Regular.Category
public import Mathlib.RingTheory.Regular.RegularSequence

/-!
# Regular sequences force vanishing of cohomology with supports

Let `M` be a module over a commutative ring `R`, let `Z` be a closed subset of `Spec R` and let
`a₁, …, a_d` be a weakly `M`-regular sequence each of whose members vanishes on `Z`. Then the
cohomology of the quasi-coherent sheaf `M~` with supports in `Z` vanishes below degree `d`:
`H^q_Z(W, M~) = 0` for `q < d` and every open `W` of `Spec R`
(`RingTheory.Sequence.IsWeaklyRegular.subsingleton_cohomologyWithSupport_tilde`). No Noetherian
hypothesis is made, and `Spec R ∖ Z` need not be quasi-compact. For a short exact
sequence `0 → P₁ → P₀ → M → 0` and a sequence `a₁, …, a_{d+1}` weakly regular on `P₀` and `P₁`
vanishing on `Z`, the coefficient sequence then gives `H^q_Z(W, M~) = 0` for `q < d`
(`CategoryTheory.ShortComplex.ShortExact.subsingleton_cohomologyWithSupport_tilde`).

The proof first treats opens `W` with `W` and `W ∖ Z` quasi-compact, by induction on `d`. The
key input, valid on any scheme, is that cohomology with supports is torsion: if `M` is a
quasi-coherent sheaf, `W` is quasi-compact and quasi-separated with `W ∖ Z` quasi-compact, and
the global function `f` vanishes on `Z`, then every class in `H^q_Z(W, M)` is killed by a power
of `f` (`AlgebraicGeometry.Scheme.Modules.exists_pow_smul_eq_zero_cohomologyWithSupport`). This
follows from the long exact sequence of supports, because the restriction maps
`Hⁱ(V, M) → Hⁱ(V ∩ D(f), M)` of quasi-coherent cohomology are localizations at the powers of `f`
and `W ∩ D(f) ⊆ W ∖ Z`. In the coefficient sequence of `0 → M~ → M~ → (M/a₁M)~ → 0`, whose first
map is multiplication by `a₁` (`TauCeti.AlgebraicGeometry.tilde_map_smul_id`), the vanishing
of `H^{q-1}_Z(W, (M/a₁M)~)` for the shorter sequence `a₂, …, a_d` makes multiplication by `a₁`
injective on `H^q_Z(W, M~)`
(`CategoryTheory.ShortComplex.ShortExact.cohomologyWithSupportMap_f_injective`), which is
`a₁`-power torsion, hence zero.

For arbitrary `W` and `Z`, put `S = V(a₁, …, a_d) ⊇ Z`. The first step, applied on the basic
opens of `Spec R`, shows that the local cohomology sheaves `𝓗_S^q(M~)` vanish for `q < d`. Then
support truncation (`CategoryTheory.Sheaf.subsingleton_supportedH_of_isZero_supportedHSheaf`)
gives `H^q_S(W, M~) = 0`, and nested supports
(`CategoryTheory.Sheaf.supportedHMap_injective_of_isZero_supportedHSheaf`) embed `H^q_Z(W, M~)`
into `H^q_S(W, M~)` for `q < d`.

## Main results

* `RingTheory.Sequence.IsWeaklyRegular.subsingleton_cohomologyWithSupport_tilde`:
  `H^q_Z(W, M~) = 0` for `q < d` when a weakly `M`-regular sequence of length `d` vanishes on `Z`.
* `CategoryTheory.ShortComplex.ShortExact.subsingleton_cohomologyWithSupport_tilde`: the
  two-term form for `0 → P₁ → P₀ → M → 0`.

## References

* K. Česnavičius and P. Scholze, *Purity for flat cohomology*, Ann. of Math. 199 (2024), proof of
  Proposition 4.1.13.
* W. Bruns and J. Herzog, *Cohen–Macaulay rings*, Theorem 3.5.7.
* A. Grothendieck, *Local cohomology*, Lecture Notes in Mathematics 41, Theorem 3.8.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry Scheme.Modules RingTheory.Sequence

variable {R : CommRingCat.{u}}

/-- The inductive step and its base case, for opens `W` with `W` and `W ∖ Z` quasi-compact. -/
private theorem subsingleton_cohomologyWithSupport_tilde_of_isCompact {rs : List R}
    {M : ModuleCat.{u} R} (hrs : IsWeaklyRegular M rs) {Z : Closeds (Spec R)}
    (hZ : ∀ r ∈ rs, (Spec R).basicOpen ((Scheme.ΓSpecIso R).inv r) ≤ Z.compl)
    {W : (Spec R).Opens} (hW : IsCompact (W : Set (Spec R)))
    (hWZ : IsCompact ((W ⊓ Z.compl : (Spec R).Opens) : Set (Spec R))) {q : ℕ}
    (hq : q < rs.length) : Subsingleton ((tilde M).cohomologyWithSupport Z W q) := by
  induction rs generalizing M q with
  | nil => simp at hq
  | cons r rs ih =>
    obtain ⟨hr, hrs⟩ := (isWeaklyRegular_cons_iff M r rs).1 hrs
    -- `0 ⟶ M~ ⟶ M~ ⟶ (M/rM)~ ⟶ 0`, whose first map is multiplication by `r`
    have hT := hr.smulShortComplex_shortExact.map_of_exact (tilde.functor R)
    have hf : ((M.smulShortComplex r).map (tilde.functor R)).f =
        (tilde M).globalSectionsSmul ((Scheme.ΓSpecIso R).inv r) :=
      tilde_map_smul_id M r
    -- multiplication by `r` is injective on `H^q_Z(W, M~)`
    have hker (x : (tilde M).cohomologyWithSupport Z W q)
        (hx : (Scheme.ΓSpecIso R).inv r • x = 0) : x = 0 := by
      rw [← cohomologyWithSupportMap_globalSectionsSmul] at hx
      rcases q with _ | q
      · rw [cohomologyWithSupportMap_apply, ← hf] at hx
        exact Abelian.Ext.postcomp_mk₀_injective_of_mono
          (hf := (shortExact_map_toSheaf hT).mono_f) _ _
          (hx.trans (Abelian.Ext.zero_comp _ _ _ _ (add_zero 0)).symm)
      · have : Subsingleton
            (((M.smulShortComplex r).map (tilde.functor R)).X₃.cohomologyWithSupport Z W q) :=
          ih hrs (fun r' hr' ↦ hZ r' (List.mem_cons_of_mem r hr')) (by simpa using hq)
        rw [← hf] at hx
        exact hT.cohomologyWithSupportMap_f_injective Z W (hx.trans (map_zero _).symm)
    have hreg : IsSMulRegular ((tilde M).cohomologyWithSupport Z W q)
        ((Scheme.ΓSpecIso R).inv r) := .of_right_eq_zero_of_smul hker
    -- and every class is killed by a power of `r`, since `r` vanishes on `Z`
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    obtain ⟨n, hn⟩ := (tilde M).exists_pow_smul_eq_zero_cohomologyWithSupport hW
      (.of_quasiSeparatedSpace _) hWZ (hZ r List.mem_cons_self) x
    exact (hreg.pow n).right_eq_zero_of_smul hn

/-- The closed subset `V(a₁, …, a_d)` of `Spec R` cut out by the members of a list. -/
private def zeroLocusClosed (rs : List R) : Closeds (Spec R) :=
  ⟨PrimeSpectrum.zeroLocus {r | r ∈ rs}, PrimeSpectrum.isClosed_zeroLocus _⟩

private lemma basicOpen_le_compl_zeroLocusClosed {rs : List R} {r : R} (hr : r ∈ rs) :
    (Spec R).basicOpen ((Scheme.ΓSpecIso R).inv r) ≤ (zeroLocusClosed rs).compl := by
  rw [basicOpen_eq_of_affine]
  intro x hx hxZ
  -- the points of `Spec R` are the primes of `R`, and `zeroLocusClosed rs` is `V(rs)` as a set
  exact (PrimeSpectrum.mem_basicOpen r x).1 hx
    ((PrimeSpectrum.mem_zeroLocus x {r | r ∈ rs}).1 hxZ hr)

/-- In `Spec R`, the complement of `V(a₁, …, a_d)` meets every quasi-compact open in a
quasi-compact open. -/
private lemma isCompact_inf_compl_zeroLocusClosed (rs : List R) {W : (Spec R).Opens}
    (hW : IsCompact (W : Set (Spec R))) :
    IsCompact ((W ⊓ (zeroLocusClosed rs).compl : (Spec R).Opens) : Set (Spec R)) := by
  have h := PrimeSpectrum.isRetrocompact_zeroLocus_compl (R := R) (List.finite_toSet rs) hW W.isOpen
  -- the points of `Spec R` are the primes of `R`, and `↑(W ⊓ Zᶜ) = ↑W ∩ Zᶜ`
  have e : ((W ⊓ (zeroLocusClosed rs).compl : (Spec R).Opens) : Set (Spec R)) =
      (PrimeSpectrum.zeroLocus {r | r ∈ rs})ᶜ ∩ (W : Set (Spec R)) :=
    Set.inter_comm _ _
  rw [e]
  exact h

/-- **Regular sequences force vanishing of cohomology with supports.** Let `M` be a module over a
commutative ring `R` and let `a₁, …, a_d` be a weakly `M`-regular sequence. If every `aᵢ` vanishes
on the closed subset `Z` of `Spec R`, then `H^q_Z(W, M~) = 0` for `q < d` and every open `W`; in
particular `H^q_Z(Spec R, M~) = 0` for `q < d`. -/
theorem _root_.RingTheory.Sequence.IsWeaklyRegular.subsingleton_cohomologyWithSupport_tilde
    {rs : List R} {M : ModuleCat.{u} R} (hrs : IsWeaklyRegular M rs) {Z : Closeds (Spec R)}
    (hZ : (Z : Set (Spec R)) ⊆ PrimeSpectrum.zeroLocus {r | r ∈ rs}) (W : (Spec R).Opens)
    {q : ℕ} (hq : q < rs.length) : Subsingleton ((tilde M).cohomologyWithSupport Z W q) := by
  -- the local cohomology sheaves along `V(a₁, …, a_d)` vanish below `d`, since the groups
  -- vanish on the basic opens
  have hsheaf : ∀ q' < rs.length, IsZero
      (((toSheaf (Spec R)).obj (tilde M)).supportedHSheaf (zeroLocusClosed rs) q') := by
    intro q' hq'
    refine (TopCat.Presheaf.isZero_presheafToSheaf_obj_iff _).2 fun x U s hx ↦ ?_
    obtain ⟨_, ⟨g, rfl⟩, hxg, hgU⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx U.isOpen
    have := subsingleton_cohomologyWithSupport_tilde_of_isCompact hrs
      (fun _ hr ↦ basicOpen_le_compl_zeroLocusClosed hr) (PrimeSpectrum.isCompact_basicOpen g)
      (isCompact_inf_compl_zeroLocusClosed rs (PrimeSpectrum.isCompact_basicOpen g)) hq'
    exact ⟨PrimeSpectrum.basicOpen g, hgU, hxg, Subsingleton.elim (α :=
      (tilde M).cohomologyWithSupport (zeroLocusClosed rs) (PrimeSpectrum.basicOpen g) q') _ _⟩
  -- support truncation along `V(a₁, …, a_d)`, and nested supports to pass to `Z`
  have := Sheaf.subsingleton_supportedH_of_isZero_supportedHSheaf _ _ hsheaf hq W
  exact (Sheaf.supportedHMap_injective_of_isZero_supportedHSheaf _
    (fun q' hq' ↦ hsheaf q' (hq'.trans hq)) (Z := Z) hZ W).subsingleton

/-- **Regular sequences force vanishing of cohomology with supports, two-term form.** Let
`0 ⟶ P₁ ⟶ P₀ ⟶ M ⟶ 0` be a short exact sequence of `R`-modules and `a₁, …, a_{d+1}` a sequence
which is weakly regular on `P₀` and on `P₁`. If every `aᵢ` vanishes on the closed subset `Z` of
`Spec R`, then `H^q_Z(W, M~) = 0` for `q < d` and every open `W`. -/
theorem _root_.CategoryTheory.ShortComplex.ShortExact.subsingleton_cohomologyWithSupport_tilde
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) {rs : List R}
    (h₁ : IsWeaklyRegular S.X₁ rs) (h₂ : IsWeaklyRegular S.X₂ rs) {Z : Closeds (Spec R)}
    (hZ : (Z : Set (Spec R)) ⊆ PrimeSpectrum.zeroLocus {r | r ∈ rs}) (W : (Spec R).Opens)
    {q : ℕ} (hq : q + 1 < rs.length) : Subsingleton ((tilde S.X₃).cohomologyWithSupport Z W q) :=
  have : Subsingleton ((S.map (tilde.functor R)).X₂.cohomologyWithSupport Z W q) :=
    h₂.subsingleton_cohomologyWithSupport_tilde hZ W (by omega)
  have : Subsingleton ((S.map (tilde.functor R)).X₁.cohomologyWithSupport Z W (q + 1)) :=
    h₁.subsingleton_cohomologyWithSupport_tilde hZ W hq
  (hS.map_of_exact (tilde.functor R)).subsingleton_cohomologyWithSupport_X₃ Z W

end TauCeti.AlgebraicGeometry
