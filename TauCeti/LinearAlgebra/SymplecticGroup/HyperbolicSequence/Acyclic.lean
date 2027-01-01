/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import TauCeti.Algebra.Homology.WordComplex
public import TauCeti.LinearAlgebra.SymplecticGroup.HyperbolicSequence.List
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.LinearAlgebra.BilinearForm.Isometry
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis.Prod
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis.Unimodular
import TauCeti.LinearAlgebra.Dimension.Basis
import TauCeti.LinearAlgebra.PerfectPairing.Finite
import TauCeti.LinearAlgebra.SymplecticGroup
import TauCeti.LinearAlgebra.Unimodular.List.Acyclic
import TauCeti.RingTheory.StableRange.Commutative

/-!
# Acyclicity of the complex of hyperbolic sequences

Let `B` be a unimodular alternating form on a module `M` of rank `2g` over a principal ideal domain
`R`, such as the standard symplectic form on `ℤ^{2g}`. The hyperbolic sequences
`(x₁, y₁), …, (x_k, y_k)` of `B` form a semi-simplicial set, whose faces delete one pair, and the
symplectic group acts on it, transitively on the sequences of each length
(`TauCeti.exists_mem_symplecticGroup_mulVec_eq`), with smaller symplectic groups as stabilizers.
This file proves that its reduced homology vanishes in the degrees `i` with `2i + 4 ≤ g`
(`LinearMap.BilinForm.IsAlt.isWordExactAt_isHyperbolicList`). This is the geometric input for the
homological stability of the groups `Sp_{2g}(R)`: in this range the spectral sequence of the action
compares the homology of `Sp_{2g}(R)` with that of the stabilizers.

The topological form of the result, for unitary groups over rings of finite unitary stable rank, is
due to Charney and to Mirzaii and van der Kallen, who show that the poset of hyperbolic unimodular
sequences is highly connected. As in `TauCeti.Algebra.Homology.WordComplex`, sequences are treated
here as words, in the alphabet `M × M`, and only the homology is considered.

## Strategy

As in the work of Mirzaii and van der Kallen, the hyperbolic sequences are compared with *mixed*
sequences, in which some of the pairs `(x, y)` are replaced by single vectors `(x, 0)`, the vectors
`x` of all pairs still forming an isotropic unimodular sequence. The link of a mixed sequence `u`
consists of the mixed sequences in the orthogonal complement of `u`. There the form is degenerate,
so the induction is carried out for submodules `S` of `M` on which `B` is the pullback of a
symplectic form of rank `2g` along a split surjection; passing to the orthogonal complement of `u`
lowers `g` by `|u|`. All sequences below are exact in the degrees `p` with `2p + 2 ≤ g`.

* *Isotropic sequences*, with single vectors only, are compared with those in a Lagrangian `L`. The
  link in `L` of a sequence `u` consists of the lists in the summand `L ∩ u^⊥`, of rank at least
  `g - |u|`, which `u` completes to a unimodular list, and is exact by van der Kallen's theorem
  (`TauCeti.HasStableRangeLE.isWordExactAt_unimodularListsIn_of_isComplemented`).
* *Mixed sequences* are compared with the isotropic ones by the gluing lemma
  (`TauCeti.IsWordExactAt.of_link`).
* *Hyperbolic sequences* are compared with the mixed ones by removing the single vectors from a
  filling of a cycle (`TauCeti.exists_mem_supported_wordBoundary_eq`). The induction does not show
  that the link of one single vector `(x, 0)` is exact in the required degree. But if `(x, y)` is a
  hyperbolic pair, each cycle on the link is homologous to one on the sequences orthogonal to both
  `x` and `y`, which is the boundary of the chain obtained by appending `(x, y)`.

## Main results

* `LinearMap.BilinForm.IsAlt.isWordExactAt_isHyperbolicList`: the hyperbolic lists of a unimodular
  alternating form of rank `2g` are exact in the degrees `p` with `2p + 2 ≤ g`.
* `TauCeti.isWordExactAt_isHyperbolicList_toBilin'_J`: the same for the standard symplectic form on
  `R^{2g}`.

## References

* R. Charney, *A generalization of a theorem of Vogtmann*, J. Pure Appl. Algebra 44 (1987),
  107–125.
* B. Mirzaii and W. van der Kallen, *Homology stability for unitary groups*, Doc. Math. 7 (2002),
  143–166, Section 3.
* W. van der Kallen, *Homology stability for linear groups*, Invent. Math. 60 (1980), 269–295.
-/

public section

open Finsupp Matrix

open LinearMap (BilinForm)

namespace TauCeti

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {B : BilinForm R M}
  {S S' : Submodule R M} {a b : M × M} {l l' : List (M × M)} {g p : ℕ}

/-! ### Mixed lists -/

variable (B) in
/-- The vectors of `S` which are orthogonal to both components of every pair of the list `l`. -/
private def perp (S : Submodule R M) (l : List (M × M)) : Submodule R M :=
  S ⊓ ⨅ a ∈ l, LinearMap.ker (B a.1) ⊓ LinearMap.ker (B a.2)

private theorem mem_perp {x : M} : x ∈ perp B S l ↔ x ∈ S ∧ ∀ a ∈ l, B a.1 x = 0 ∧ B a.2 x = 0 := by
  simp [perp]

private theorem perp_nil : perp B S [] = S := by
  ext; simp [mem_perp]

private theorem perp_append : perp B S (l ++ l') = perp B (perp B S l) l' := by
  ext x
  simp only [mem_perp, List.mem_append]
  grind

private theorem perp_cons : perp B S (a :: l) = perp B (perp B S [a]) l :=
  perp_append (l := [a])

private theorem perp_le : perp B S l ≤ S := fun _ hx ↦ (mem_perp.1 hx).1

variable (B) in
/-- The letters of the mixed lists: pairs `(x, y)` in `S` which are hyperbolic, `B y x = 1`, or of
the form `(x, 0)` for a vector `x` which is part of a hyperbolic pair of `S`. -/
private def IsLetter (S : Submodule R M) (a : M × M) : Prop :=
  a.1 ∈ S ∧ ∃ y ∈ S, B y a.1 = 1 ∧ (a.2 = y ∨ a.2 = 0)

private theorem IsLetter.mono (h : S ≤ S') (ha : IsLetter B S a) : IsLetter B S' a := by
  obtain ⟨h₁, y, hy, h₂⟩ := ha
  exact ⟨h h₁, y, h hy, h₂⟩

private theorem IsLetter.snd_mem (ha : IsLetter B S a) : a.2 ∈ S := by
  obtain ⟨-, y, hy, -, h | h⟩ := ha <;> simp [h, hy]

variable (B) in
/-- The lists of letters in which every letter is orthogonal to the preceding ones and is a letter
of their orthogonal complement. Those consisting of hyperbolic pairs are the hyperbolic lists in
`S`, and those consisting of letters `(x, 0)` are the isotropic unimodular sequences. -/
private def IsMixedList : Submodule R M → List (M × M) → Prop
  | _, [] => True
  | S, a :: l => IsLetter B S a ∧ IsMixedList (perp B S [a]) l

private theorem isMixedList_singleton : IsMixedList B S [a] ↔ IsLetter B S a :=
  and_iff_left trivial

private theorem isMixedList_cons :
    IsMixedList B S (a :: l) ↔ IsLetter B S a ∧ IsMixedList B (perp B S [a]) l :=
  Iff.rfl

private theorem isMixedList_append :
    IsMixedList B S (l ++ l') ↔ IsMixedList B S l ∧ IsMixedList B (perp B S l) l' := by
  induction l generalizing S with
  | nil => simp [IsMixedList, perp_nil]
  | cons a l ih => rw [List.cons_append, isMixedList_cons, isMixedList_cons, ih,
      perp_cons (l := l), and_assoc]

private theorem IsMixedList.mono (h : S ≤ S') (hl : IsMixedList B S l) : IsMixedList B S' l := by
  induction l generalizing S S' with
  | nil => trivial
  | cons a l ih =>
    exact ⟨hl.1.mono h, ih (fun x hx ↦ mem_perp.2 ⟨h (perp_le hx), (mem_perp.1 hx).2⟩) hl.2⟩

private theorem IsMixedList.sublist (h : IsMixedList B S l) (hl : l'.Sublist l) :
    IsMixedList B S l' := by
  induction hl generalizing S with
  | slnil => trivial
  | cons a _ ih => exact (ih h.2).mono perp_le
  | cons_cons a _ ih => exact ⟨h.1, ih h.2⟩

/-- Exchanging the first two letters of a mixed list. -/
private theorem isLetter_swap (hB : B.IsAlt) (ha : IsLetter B S a)
    (hb : IsLetter B (perp B S [a]) b) : IsLetter B S b ∧ IsLetter B (perp B S [b]) a := by
  refine ⟨hb.mono perp_le, ?_⟩
  have hb₂ := (mem_perp.1 hb.snd_mem).2 a (by simp)
  obtain ⟨hb₁, d, hd, hdb, hbd⟩ := hb
  obtain ⟨haS, y, hy, hya, hay⟩ := ha
  obtain ⟨hbS, hb₁⟩ := mem_perp.1 hb₁
  obtain ⟨hdS, hd⟩ := mem_perp.1 hd
  replace hb₁ := hb₁ a (by simp)
  replace hd := hd a (by simp)
  have hbd' : B b.1 d = -1 := by rw [← hB.neg_eq, hdb]
  refine ⟨mem_perp.2 ⟨haS, by simp [hB.isRefl _ _ hb₁.1, hB.isRefl _ _ hb₂.1]⟩, ?_⟩
  obtain rfl | ha0 := hay
  · exact ⟨a.2, mem_perp.2 ⟨hy, by simp [hB.isRefl _ _ hb₁.2, hB.isRefl _ _ hb₂.2]⟩, hya, .inl rfl⟩
  -- correct the dual vector `y` of `a.1` to make it orthogonal to `b.1` and to its dual vector `d`
  have h₁ : B b.1 (y - B y b.1 • d + B y d • b.1) = 0 := by
    simp [hB.self_eq_zero, hbd', ← hB.neg_eq y b.1]
  have h₂ : B d (y - B y b.1 • d + B y d • b.1) = 0 := by
    simp [hB.self_eq_zero, hdb, ← hB.neg_eq y d]
  refine ⟨y - B y b.1 • d + B y d • b.1, mem_perp.2 ⟨S.add_mem (S.sub_mem hy (S.smul_mem _ hdS))
    (S.smul_mem _ hbS), ?_⟩, ?_, .inr ha0⟩
  · obtain h | h := hbd <;> simp [h, h₁, h₂, -map_add, -map_sub]
  · simp [hya, hB.isRefl _ _ hd.1, hB.isRefl _ _ hb₁.1]

private theorem IsMixedList.perm (hB : B.IsAlt) (h : IsMixedList B S l) (hl : l.Perm l') :
    IsMixedList B S l' := by
  induction hl generalizing S with
  | nil => trivial
  | cons a _ ih => exact ⟨h.1, ih h.2⟩
  | swap a b l =>
    obtain ⟨h₁, h₂⟩ := isLetter_swap hB h.1 h.2.1
    refine ⟨h₁, h₂, ?_⟩
    have := h.2.2
    rw [← perp_cons] at this ⊢
    exact this.mono fun x hx ↦ by simpa [mem_perp, and_comm] using hx
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ h)

/-- The link of a mixed list `l` consists of the mixed lists in its orthogonal complement. -/
private theorem isMixedList_append_iff (hB : B.IsAlt) (hl : IsMixedList B S l) :
    IsMixedList B S (l' ++ l) ↔ IsMixedList B (perp B S l) l' :=
  ⟨fun h ↦ (isMixedList_append.1 (h.perm hB List.perm_append_comm)).2,
    fun h ↦ (isMixedList_append.2 ⟨hl, h⟩).perm hB List.perm_append_comm⟩

/-- A mixed list without letters `(x, 0)` is a hyperbolic list. -/
private theorem isMixedList_iff_isHyperbolicList (hl : ∀ a ∈ l, a.2 ≠ 0) :
    IsMixedList B S l ↔ (∀ a ∈ l, a.1 ∈ S ∧ a.2 ∈ S) ∧ B.IsHyperbolicList l := by
  induction l generalizing S with
  | nil => simp [IsMixedList]
  | cons a l ih =>
    rw [isMixedList_cons, ih fun b hb ↦ hl b (by simp [hb]),
      LinearMap.BilinForm.isHyperbolicList_cons]
    have : IsLetter B S a ↔ (a.1 ∈ S ∧ a.2 ∈ S) ∧ B a.2 a.1 = 1 := by
      refine ⟨fun h ↦ ⟨⟨h.1, h.snd_mem⟩, ?_⟩, fun h ↦ ⟨h.1.1, a.2, h.1.2, h.2, .inl rfl⟩⟩
      obtain ⟨-, y, -, hy, h | h⟩ := h
      · rwa [h]
      · exact (hl a (by simp) h).elim
    simp only [this, mem_perp, List.mem_singleton, forall_eq, List.forall_mem_cons]
    grind

/-! ### The rank of the orthogonal complement -/

variable (B) in
/-- The form `B` on `S` is the pullback of the standard symplectic form of rank `2g` along a split
surjection. So `S` is the orthogonal sum of its radical and of a unimodular module of rank `2g`. -/
private def HasHyperbolicRank (S : Submodule R M) (g : ℕ) : Prop :=
  ∃ (φ : (Fin g ⊕ Fin g → R) →ₗ[R] M) (θ : M →ₗ[R] (Fin g ⊕ Fin g → R)),
    (∀ c, φ c ∈ S) ∧ (∀ c, θ (φ c) = c) ∧ ∀ x ∈ S, ∀ y ∈ S, B x y = toBilin' (J _ R) (θ x) (θ y)

/-- A list of letters `(x, 0)` in `S` is a mixed list exactly when the vectors `x` are mutually
orthogonal and their coordinates form a unimodular list. -/
private theorem isMixedList_iff_isUnimodularList (hB : B.IsAlt)
    {φ : (Fin g ⊕ Fin g → R) →ₗ[R] M} {θ : M →ₗ[R] (Fin g ⊕ Fin g → R)} (hφ : ∀ c, φ c ∈ S)
    (hθ : ∀ c, θ (φ c) = c) (hBθ : ∀ x ∈ S, ∀ y ∈ S, B x y = toBilin' (J _ R) (θ x) (θ y))
    (hl : ∀ a ∈ l, a.2 = 0) :
    IsMixedList B S l ↔ (∀ a ∈ l, a.1 ∈ S) ∧ (l.Pairwise fun a b ↦ B a.1 b.1 = 0) ∧
      IsUnimodularList R (l.map fun a ↦ θ a.1) := by
  induction l with
  | nil => simp [IsMixedList]
  | cons a l ih =>
    have hl' (b) (hb : b ∈ l) : b.2 = 0 := hl b (by simp [hb])
    have hperp {x : M} : x ∈ perp B S l ↔ x ∈ S ∧ ∀ b ∈ l, B b.1 x = 0 := by
      refine mem_perp.trans (and_congr_right fun _ ↦ forall₂_congr fun b hb ↦ ?_)
      simp [hl' b hb]
    -- a functional on the coordinates is the pairing with a vector of `S`
    have hdual (f : (Fin g ⊕ Fin g → R) →ₗ[R] R) : ∃ y ∈ S, ∀ x ∈ S, B y x = f (θ x) := by
      obtain ⟨c, rfl⟩ :=
        (LinearMap.IsPerfPair.bijective_left (toBilin' (J (Fin g) R))).surjective f
      exact ⟨φ c, hφ c, fun x hx ↦ by rw [hBθ _ (hφ c) x hx, hθ]⟩
    have hswap : IsMixedList B S (a :: l) ↔ IsMixedList B S l ∧ IsLetter B (perp B S l) a := by
      rw [← isMixedList_singleton, ← isMixedList_append]
      exact ⟨fun h ↦ h.perm hB (List.perm_append_singleton a l).symm,
        fun h ↦ h.perm hB (List.perm_append_singleton a l)⟩
    rw [hswap, ih hl', List.map_cons, isUnimodularList_cons, List.forall_mem_cons,
      List.pairwise_cons]
    have hletter : IsLetter B (perp B S l) a ↔
        a.1 ∈ perp B S l ∧ ∃ y ∈ perp B S l, B y a.1 = 1 := by
      simp [IsLetter, hl a (by simp)]
    rw [hletter]
    refine ⟨fun ⟨⟨h₁, h₂, h₃⟩, h₄, y, hy, hya⟩ ↦ ?_,
      fun ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, ⟨f, hf, hfl⟩, h₅⟩ ↦ ?_⟩
    · rw [hperp] at h₄ hy
      refine ⟨⟨h₄.1, h₁⟩, ⟨fun b hb ↦ hB.isRefl _ _ (h₄.2 b hb), h₂⟩,
        ⟨toBilin' (J _ R) (θ y), by rw [← hBθ _ hy.1 _ h₄.1, hya], fun v hv ↦ ?_⟩, h₃⟩
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hv
      rw [← hBθ _ hy.1 _ (h₁ b hb), hB.isRefl _ _ (hy.2 b hb)]
    · obtain ⟨y, hy, hyf⟩ := hdual f
      refine ⟨⟨h₂, h₄, h₅⟩, hperp.2 ⟨h₁, fun b hb ↦ hB.isRefl _ _ (h₃ b hb)⟩, y,
        hperp.2 ⟨hy, fun b hb ↦ hB.isRefl _ _ ?_⟩, by rw [hyf _ h₁, hf]⟩
      rw [hyf _ (h₂ b hb)]
      exact hfl _ (List.mem_map_of_mem hb)

/-- Let `(x, y)` be a hyperbolic pair of `S`, and let `l` be a hyperbolic list in the orthogonal
complement of `x`. The link of `l` in the hyperbolic lists orthogonal to both `x` and `y` is again
the set of hyperbolic lists in the orthogonal complement of a hyperbolic list: subtracting multiples
of `x` from the vectors of `l` makes them orthogonal to `y`, and changes neither the form on them
nor their pairings with vectors orthogonal to `x`. -/
private theorem exists_isMixedList_link_eq (hB : B.IsAlt) {x y : M}
    (hxy : IsLetter B S (x, y)) (hyx : B y x = 1) (hl0 : ∀ b ∈ l, b.2 ≠ 0)
    (hl : IsMixedList B (perp B S [(x, 0)]) l) :
    ∃ l' : List (M × M), l'.length = l.length + 1 ∧ IsMixedList B S l' ∧
      {z | (∀ b ∈ z, b ∈ {b : M × M | b.1 ∈ perp B S [(x, y)] ∧ b.2 ∈ perp B S [(x, y)]}) ∧
        z ++ l ∈ {l | IsMixedList B (perp B S [(x, 0)]) l ∧ ∀ b ∈ l, b.2 ≠ 0}} =
      {l | IsMixedList B (perp B S l') l ∧ ∀ b ∈ l, b.2 ≠ 0} := by
  have hperp {m : M} : m ∈ perp B S [(x, y)] ↔ m ∈ perp B S [(x, 0)] ∧ B y m = 0 := by
    simp [mem_perp, and_assoc]
  have hx0 {m : M} (hm : m ∈ perp B S [(x, 0)]) : B x m = 0 := by
    simpa using (mem_perp.1 hm).2
  have hxx : x ∈ perp B S [(x, 0)] := by simpa [mem_perp, hB.self_eq_zero] using hxy.1
  let σ (m : M) : M := m - B y m • x
  have hσT {m : M} (hm : m ∈ perp B S [(x, 0)]) : σ m ∈ perp B S [(x, y)] :=
    hperp.2 ⟨Submodule.sub_mem _ hm (Submodule.smul_mem _ _ hxx), by simp [σ, hyx]⟩
  have hσB (m : M) {m' : M} (hm' : B x m' = 0) : B (σ m) m' = B m m' := by simp [σ, hm']
  have hl' := (isMixedList_iff_isHyperbolicList hl0).1 hl
  have hσ (m) (hm : m ∈ perp B S [(x, 0)]) (m') (hm' : m' ∈ perp B S [(x, 0)]) :
      B (σ m) (σ m') = B m m' := by
    rw [hσB m (hx0 (hperp.1 (hσT hm')).1), ← hB.neg_eq, hσB m' (hx0 hm), hB.neg_eq]
  have hσ0 : ∀ b ∈ l.map (Prod.map σ σ), b.2 ≠ 0 := by
    intro b hb h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    have h₁ := hσB c.2 (hx0 (hl'.1 c hc).1)
    rw [(LinearMap.BilinForm.isHyperbolicList_iff.1 hl'.2).1 c hc] at h₁
    rw [Prod.map_snd] at h
    exact hl0 c hc (Module.eq_zero_of_zero_eq_one (R := R) c.2 (by simpa [h] using h₁))
  have hmem {m : M} : m ∈ perp B S ((x, y) :: l.map (Prod.map σ σ)) ↔
      m ∈ perp B S [(x, y)] ∧ m ∈ perp B (perp B S [(x, 0)]) l := by
    rw [perp_cons, mem_perp, mem_perp (l := l), List.forall_mem_map]
    refine and_congr_right fun hm ↦ ?_
    rw [and_iff_right (hperp.1 hm).1]
    simp [hσB _ (hx0 (hperp.1 hm).1)]
  refine ⟨(x, y) :: l.map (Prod.map σ σ), by simp, ⟨hxy, ?_⟩, ?_⟩
  · refine (isMixedList_iff_isHyperbolicList hσ0).2 ⟨fun b hb ↦ ?_,
      (LinearMap.BilinForm.isHyperbolicList_map_iff hl'.1 hσ).2 hl'.2⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    exact ⟨hσT (hl'.1 c hc).1, hσT (hl'.1 c hc).2⟩
  · ext z
    simp only [Set.mem_ofPred_eq, isMixedList_append_iff hB hl, List.forall_mem_append]
    refine ⟨fun ⟨h₁, h₂, h₃, _⟩ ↦ ⟨?_, h₃⟩, fun ⟨h₁, h₃⟩ ↦ ?_⟩
    · obtain ⟨h₂, h₄⟩ := (isMixedList_iff_isHyperbolicList h₃).1 h₂
      exact (isMixedList_iff_isHyperbolicList h₃).2
        ⟨fun b hb ↦ ⟨hmem.2 ⟨(h₁ b hb).1, (h₂ b hb).1⟩, hmem.2 ⟨(h₁ b hb).2, (h₂ b hb).2⟩⟩, h₄⟩
    · obtain ⟨h₁, h₄⟩ := (isMixedList_iff_isHyperbolicList h₃).1 h₁
      exact ⟨fun b hb ↦ ⟨(hmem.1 (h₁ b hb).1).1, (hmem.1 (h₁ b hb).2).1⟩,
        (isMixedList_iff_isHyperbolicList h₃).2
          ⟨fun b hb ↦ ⟨(hmem.1 (h₁ b hb).1).2, (hmem.1 (h₁ b hb).2).2⟩, h₄⟩, h₃, hl0⟩

variable [IsDomain R] [IsPrincipalIdealRing R]

/-- Splitting off a hyperbolic pair from the standard symplectic form. -/
private theorem exists_isometryEquiv_prod {x y : Fin g ⊕ Fin g → R}
    (h : toBilin' (J _ R) y x = 1) :
    ∃ (m : ℕ) (e : (toBilin' (J (Fin g) R)).IsometryEquiv
        ((toBilin' (J Unit R)).prod (toBilin' (J (Fin m) R)))), g = m + 1 ∧
      e x = (Pi.single (.inl ()) 1, 0) ∧ e y = (Pi.single (.inr ()) 1, 0) := by
  have hJ := isAlt_toBilin'_J (Fin g) R
  obtain ⟨m, e, he⟩ := hJ.exists_isometryEquiv_prod_of_isPerfPair
    (v := Sum.elim (fun _ : Unit ↦ x) fun _ ↦ y) (by
      have h' : toBilin' (J _ R) x y = -1 := by rw [← hJ.neg_eq, h]
      rintro (i | i) (j | j) <;>
        simp only [Sum.elim_inl, Sum.elim_inr, hJ.self_eq_zero, h, h'] <;> simp [J])
  refine ⟨m, e, ?_, he (.inl ()), he (.inr ())⟩
  have := e.toLinearEquiv.finrank_eq
  simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_unit] at this
  omega

/-- **The rank drops by one.** The orthogonal complement of a letter of `S` has hyperbolic rank one
less than `S`. -/
private theorem HasHyperbolicRank.perp_singleton (hS : HasHyperbolicRank B S g)
    (ha : IsLetter B S a) : ∃ m, g = m + 1 ∧ HasHyperbolicRank B (perp B S [a]) m := by
  obtain ⟨φ, θ, hφ, hθ, hBθ⟩ := hS
  obtain ⟨haS, y, hy, hya, hay⟩ := ha
  obtain ⟨m, e, hg, hex, hey⟩ := exists_isometryEquiv_prod ((hBθ _ hy _ haS).symm.trans hya)
  have hBe (x) (hx : x ∈ S) (z) (hz : z ∈ S) : B x z = toBilin' (J _ R) (e (θ x)).1 (e (θ z)).1 +
      toBilin' (J _ R) (e (θ x)).2 (e (θ z)).2 := by
    rw [hBθ x hx z hz, ← e.map_app, LinearMap.BilinForm.prod_apply]
  refine ⟨m, hg, φ ∘ₗ e.symm.toLinearEquiv.toLinearMap ∘ₗ LinearMap.inr R _ _,
    LinearMap.snd R _ _ ∘ₗ e.toLinearEquiv.toLinearMap ∘ₗ θ, fun c ↦ ?_, fun c ↦ ?_,
    fun x hx z hz ↦ ?_⟩
  · refine mem_perp.2 ⟨hφ _, ?_⟩
    have h₁ : B a.1 (φ (e.symm (0, c))) = 0 := by simp [hBe _ haS _ (hφ _), hθ, hex]
    have h₂ : B y (φ (e.symm (0, c))) = 0 := by simp [hBe _ hy _ (hφ _), hθ, hey]
    obtain h | h := hay <;> simp [h, h₁, h₂]
  · simp [hθ]
  · obtain ⟨hx, hax⟩ := mem_perp.1 hx
    obtain ⟨hz, haz⟩ := mem_perp.1 hz
    -- orthogonality to `a.1` means that the second coordinate in the split plane vanishes
    have h₀ (w) (hw : w ∈ S) (haw : B a.1 w = 0) : (e (θ w)).1 (.inr ()) = 0 := by
      simpa [hBe _ haS _ hw, hex, toBilin'_J_apply] using haw
    have hplane : toBilin' (J Unit R) (e (θ x)).1 (e (θ z)).1 = 0 := by
      simp [toBilin'_J_apply, h₀ x hx (hax a (by simp)).1, h₀ z hz (haz a (by simp)).1]
    rw [hBe x hx z hz, hplane, zero_add]
    simp

/-- The orthogonal complement in `S` of a mixed list with `k` letters has hyperbolic rank smaller
by `k`. -/
private theorem HasHyperbolicRank.perp (hS : HasHyperbolicRank B S g) (hl : IsMixedList B S l) :
    ∃ m, g = m + l.length ∧ HasHyperbolicRank B (perp B S l) m := by
  induction l generalizing S g with
  | nil => exact ⟨g, rfl, by rwa [perp_nil]⟩
  | cons a l ih =>
    obtain ⟨m, rfl, hm⟩ := hS.perp_singleton hl.1
    obtain ⟨m', rfl, hm'⟩ := ih hm hl.2
    exact ⟨m', by rw [List.length_cons]; ring, by rwa [perp_cons]⟩

/-! ### Isotropic sequences -/

/-- The coordinates of the vectors of the Lagrangian `L = φ (R^g ⊕ 0)` which are orthogonal to the
first components of the pairs in `l` form a direct summand of `R^{2g}` of rank at least
`g - |l|`. -/
private theorem exists_isComplemented_lagrangian (φ : (Fin g ⊕ Fin g → R) →ₗ[R] M)
    (l : List (M × M)) :
    ∃ K : Submodule R (Fin g ⊕ Fin g → R), IsComplemented K ∧
      g ≤ Module.finrank R K + l.length ∧
      ∀ v, v ∈ K ↔ (∃ c : Fin g → R, v = Sum.elim c 0) ∧ ∀ a ∈ l, B a.1 (φ v) = 0 := by
  let T : (Fin g ⊕ Fin g → R) →ₗ[R] (Fin g → R) × (Fin l.length → R) :=
    (LinearMap.funLeft R R Sum.inr).prod (LinearMap.pi fun i ↦ B l[i].1 ∘ₗ φ)
  refine ⟨LinearMap.ker T, ?_, ?_, fun v ↦ ?_⟩
  · rw [← LinearMap.ker_rangeRestrict]
    exact LinearMap.isComplemented_ker_of_surjective _ T.surjective_rangeRestrict
  · have h₁ := T.finrank_range_add_finrank_ker
    have h₂ := (LinearMap.range T).finrank_le
    simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_sum,
      Fintype.card_fin] at h₁ h₂
    omega
  · rw [LinearMap.ker_prod, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker]
    refine and_congr ⟨fun h ↦ ⟨v ∘ Sum.inl, ?_⟩, ?_⟩ ?_
    · have h' : v ∘ Sum.inr = 0 := by simpa [funext_iff, LinearMap.funLeft_apply] using h
      rw [← h', Sum.elim_comp_inl_inr]
    · rintro ⟨c, rfl⟩
      ext; simp [LinearMap.funLeft_apply]
    · simp [funext_iff, List.forall_mem_iff_getElem, Fin.forall_iff]

variable (k : Type*) [Ring k]

/-- The links in a Lagrangian `L = φ (R^g ⊕ 0)` of the isotropic unimodular sequences `l` are
described by unimodular lists in a direct summand of `R^{2g}`, to which van der Kallen's acyclicity
theorem applies. -/
private theorem isWordExactAt_lagrangian (hB : B.IsAlt)
    {φ : (Fin g ⊕ Fin g → R) →ₗ[R] M} {θ : M →ₗ[R] (Fin g ⊕ Fin g → R)} (hφ : ∀ c, φ c ∈ S)
    (hθ : ∀ c, θ (φ c) = c) (hBθ : ∀ x ∈ S, ∀ y ∈ S, B x y = toBilin' (J _ R) (θ x) (θ y))
    (hl : ∀ a ∈ l, a.2 = 0) (hlS : IsMixedList B S l) (hp : p + 2 * l.length + 2 ≤ g) :
    IsWordExactAt k {x | (∀ a ∈ x, a ∈ {a : M × M | ∃ c : Fin g → R, a = (φ (Sum.elim c 0), 0)}) ∧
      x ++ l ∈ {l | IsMixedList B S l ∧ ∀ a ∈ l, a.2 = 0}} p := by
  obtain ⟨K, hK, hKr, hT⟩ := exists_isComplemented_lagrangian (B := B) φ l
  have hlS' := (isMixedList_iff_isUnimodularList hB hφ hθ hBθ hl).1 hlS
  have hLL (c d : Fin g → R) : B (φ (Sum.elim c 0)) (φ (Sum.elim d 0)) = 0 := by
    simp [hBθ _ (hφ _) _ (hφ _), hθ]
  have hR := hasStableRangeLE_two_of_dimensionLEOne R
  refine (hR.isWordExactAt_unimodularListsIn_of_isComplemented k hK (Module.finBasis R K)
    (l.map fun a ↦ θ a.1) ?_).of_map
    (fun a ↦ θ a.1) (fun v ↦ (φ v, 0)) (fun x hx ↦ ?_) (fun x hx ↦ ?_) fun x hx ↦ ?_
  · rw [List.length_map]
    omega
  · have h := (isMixedList_iff_isUnimodularList hB hφ hθ hBθ hx.2.2).1 hx.2.1
    refine mem_unimodularListsIn.2 ⟨fun v hv ↦ ?_, by simpa using h.2.2⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
    obtain ⟨c, rfl⟩ := hx.1 a ha
    rw [hθ]
    exact (hT _).2 ⟨⟨c, rfl⟩, fun b hb ↦
      hB.isRefl _ _ ((List.pairwise_append.1 h.2.1).2.2 _ ha b hb)⟩
  · rw [mem_unimodularListsIn] at hx
    have hx' (v) (hv : v ∈ x) := (hT _).1 (hx.1 v hv)
    have h0 : ∀ a ∈ x.map (fun v ↦ (φ v, (0 : M))) ++ l, a.2 = 0 := by
      simpa [or_imp, forall_and] using hl
    refine ⟨fun a ha ↦ ?_, (isMixedList_iff_isUnimodularList hB hφ hθ hBθ h0).2
      ⟨fun a ha ↦ ?_, List.pairwise_append.2 ⟨List.pairwise_map.2 ?_, hlS'.2.1, ?_⟩, ?_⟩, h0⟩
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ha
      obtain ⟨⟨c, rfl⟩, -⟩ := hx' v hv
      exact ⟨c, rfl⟩
    · obtain ha | ha := List.mem_append.1 ha
      · obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
        exact hφ v
      · exact hlS'.1 a ha
    · refine List.pairwise_of_forall_mem_list fun v hv w hw ↦ ?_
      obtain ⟨⟨c, rfl⟩, -⟩ := hx' v hv
      obtain ⟨⟨d, rfl⟩, -⟩ := hx' w hw
      exact hLL c d
    · intro a ha b hb
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ha
      exact hB.isRefl _ _ ((hx' v hv).2 b hb)
    · simpa [Function.comp_def, hθ] using hx.2
  · rw [List.map_map]
    refine (List.map_congr_left fun a ha ↦ ?_).trans (List.map_id x)
    obtain ⟨c, rfl⟩ := hx.1 a ha
    simp [hθ]

/-- The isotropic unimodular sequences in `S` are exact in the degrees `p` with `2p + 2 ≤ g`. -/
private theorem HasHyperbolicRank.isWordExactAt_isotropic (hB : B.IsAlt)
    (hS : HasHyperbolicRank B S g) (hp : 2 * p + 2 ≤ g) :
    IsWordExactAt k {l | IsMixedList B S l ∧ ∀ a ∈ l, a.2 = 0} p := by
  obtain ⟨φ, θ, hφ, hθ, hBθ⟩ := hS
  refine .of_link (X := {a | ∃ c : Fin g → R, a = (φ (Sum.elim c 0), 0)})
    (fun l hl l' h ↦ ⟨hl.1.sublist h, fun a ha ↦ hl.2 a (h.subset ha)⟩) ?_ fun v _ t ht htp ↦ ?_
  · simpa [and_comm] using isWordExactAt_lagrangian k (l := []) (p := p) hB hφ hθ hBθ (by simp)
      trivial (by simp; omega)
  · exact isWordExactAt_lagrangian k hB hφ hθ hBθ ht.2 ht.1 (by rw [List.length_cons]; omega)

/-! ### Mixed and hyperbolic sequences -/

/-- The mixed lists in `S` are exact in the degrees `p` with `2p + 2 ≤ g`. -/
private theorem HasHyperbolicRank.isWordExactAt_mixed (hB : B.IsAlt)
    (hS : HasHyperbolicRank B S g) (hp : 2 * p + 2 ≤ g) :
    IsWordExactAt k {l | IsMixedList B S l} p := by
  refine .of_link (X := {a | a.2 = 0}) (fun l hl l' ↦ IsMixedList.sublist hl)
    (hS.isWordExactAt_isotropic k hB hp) fun v _ t ht htp ↦ ?_
  obtain ⟨m, hm, hS'⟩ := hS.perp ht
  rw [List.length_cons] at hm
  convert hS'.isWordExactAt_isotropic k hB (p := p - (t.length + 1)) (by omega) using 1
  ext x
  simp only [Set.mem_ofPred_eq, isMixedList_append_iff hB ht, and_comm]

/-- The cycles on the hyperbolic lists in the orthogonal complement of a letter `(x, 0)` bound in
the hyperbolic lists in `S`. Let `(x, y)` be a hyperbolic pair of `S`. Such a cycle is homologous to
one on the lists orthogonal to both `x` and `y`, to which the pair `(x, y)` can be appended. -/
private theorem exists_wordBoundary_eq_of_letter (hB : B.IsAlt) (hS : HasHyperbolicRank B S g)
    (hp : 2 * p + 2 ≤ g)
    (ih : ∀ q < p, ∀ (S : Submodule R M) (m : ℕ), HasHyperbolicRank B S m → 2 * q + 2 ≤ m →
      IsWordExactAt k {l | IsMixedList B S l ∧ ∀ a ∈ l, a.2 ≠ 0} q)
    {x : M} (hx : IsLetter B S (x, 0)) {z : List (M × M) →₀ k}
    (hz : z ∈ supported k k {l ∈ {l | IsMixedList B (perp B S [(x, 0)]) l ∧ ∀ b ∈ l, b.2 ≠ 0} |
      l.length = p}) (hdz : wordBoundary k (M × M) z = 0) :
    ∃ y ∈ supported k k {l ∈ {l | IsMixedList B S l ∧ ∀ b ∈ l, b.2 ≠ 0} | l.length = p + 1},
      wordBoundary k (M × M) y = z := by
  obtain ⟨hxS, y, hy, hyx, -⟩ := hx
  have hxy : IsLetter B S (x, y) := ⟨hxS, y, hy, hyx, .inl rfl⟩
  have hy0 : y ≠ 0 := by rintro rfl; simp at hyx
  have hlink (v : M × M) (t : List (M × M))
      (ht : v :: t ∈ {l | IsMixedList B (perp B S [(x, 0)]) l ∧ ∀ b ∈ l, b.2 ≠ 0})
      (htp : t.length < p) : IsWordExactAt k
        {z | (∀ b ∈ z, b ∈ {b : M × M | b.1 ∈ perp B S [(x, y)] ∧ b.2 ∈ perp B S [(x, y)]}) ∧
          z ++ v :: t ∈ {l | IsMixedList B (perp B S [(x, 0)]) l ∧ ∀ b ∈ l, b.2 ≠ 0}}
        (p - (t.length + 1)) := by
    obtain ⟨l', hl', hl'S, h⟩ := exists_isMixedList_link_eq hB hxy hyx ht.2 ht.1
    obtain ⟨m, hm, hS'⟩ := hS.perp hl'S
    rw [List.length_cons] at hl'
    rw [h]
    exact ih _ (by omega) _ m hS' (by omega)
  have happ (l : List (M × M)) (hl : l ∈ {l ∈ {l | IsMixedList B (perp B S [(x, 0)]) l ∧
      ∀ b ∈ l, b.2 ≠ 0} | ∀ b ∈ l, b.1 ∈ perp B S [(x, y)] ∧ b.2 ∈ perp B S [(x, y)]}) :
      l ++ [(x, y)] ∈ {l | IsMixedList B S l ∧ ∀ b ∈ l, b.2 ≠ 0} := by
    refine ⟨(isMixedList_append_iff hB (isMixedList_singleton.2 hxy)).2
      ((isMixedList_iff_isHyperbolicList hl.1.2).2
        ⟨hl.2, ((isMixedList_iff_isHyperbolicList hl.1.2).1 hl.1.1).2⟩), ?_⟩
    simpa [or_imp, forall_and, hy0] using hl.1.2
  obtain ⟨q, hq, hzq⟩ := exists_sub_wordBoundary_mem_supported
    (F := {l | IsMixedList B (perp B S [(x, 0)]) l ∧ ∀ b ∈ l, b.2 ≠ 0})
    (fun l hl l' h ↦ ⟨hl.1.sublist h, fun b hb ↦ hl.2 b (h.subset hb)⟩)
    (fun v _ t ht htp ↦ hlink v t ht htp) hz hdz
  obtain ⟨q', hq', h⟩ := exists_wordBoundary_eq_of_append_singleton_mem (a := (x, y))
    (G := {l | IsMixedList B S l ∧ ∀ b ∈ l, b.2 ≠ 0}) happ hzq
    (by rw [map_sub, hdz, wordBoundary_wordBoundary, sub_zero])
  exact ⟨q + q', add_mem (supported_mono
    (by exact fun l hl ↦ ⟨⟨hl.1.1.mono perp_le, hl.1.2⟩, hl.2⟩) hq) hq',
    by rw [map_add, h, add_sub_cancel]⟩

/-- The hyperbolic lists in `S` are exact in the degrees `p` with `2p + 2 ≤ g`. -/
private theorem HasHyperbolicRank.isWordExactAt_hyperbolic (hB : B.IsAlt)
    (hS : HasHyperbolicRank B S g) (hp : 2 * p + 2 ≤ g) :
    IsWordExactAt k {l | IsMixedList B S l ∧ ∀ a ∈ l, a.2 ≠ 0} p := by
  induction p using Nat.strong_induction_on generalizing S g with
  | _ p ih =>
    rw [isWordExactAt_iff]
    intro z hz hdz
    obtain ⟨y, hy, rfl⟩ := isWordExactAt_iff.1 (hS.isWordExactAt_mixed k hB hp) z
      (supported_mono (by exact fun l hl ↦ ⟨hl.1.1, hl.2⟩) hz) hdz
    refine exists_mem_supported_wordBoundary_eq (X := {a : M × M | a.2 ≠ 0})
      (fun l hl l' ↦ IsMixedList.sublist hl) (fun v hv hvS x hx hdx ↦ ?_)
      (fun v _ t ht0 ht htp ↦ ?_) hy (supported_mono (by exact fun l hl ↦ hl.1.2) hz)
    · obtain ⟨v, v'⟩ := v
      obtain rfl : v' = 0 := by simpa using hv
      refine exists_wordBoundary_eq_of_letter k hB hS hp (fun q hq S m hS hm ↦ ih q hq hS hm) hvS.1
        (supported_mono (by exact fun l hl ↦
          ⟨⟨(isMixedList_append_iff hB hvS).1 hl.1.2, hl.1.1⟩, hl.2⟩) hx) hdx
    · obtain ⟨m, hm, hS'⟩ := hS.perp ht
      have := List.length_pos_of_ne_nil ht0
      rw [List.length_cons] at hm
      convert ih (p - t.length) (by omega) hS' (by omega) using 1
      ext x
      simp only [Set.mem_ofPred_eq, isMixedList_append_iff hB ht, and_comm]

end TauCeti

open TauCeti

variable {R M : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup M]
  [Module R M] (k : Type*) [Ring k] {p : ℕ}

/-- **Acyclicity of the complex of hyperbolic sequences.** Let `B` be a unimodular alternating form
on a module `M` of rank `2g` over a principal ideal domain. The hyperbolic lists of `B`, that is,
the sequences of mutually orthogonal hyperbolic pairs, form a semi-simplicial set whose augmented
chain complex is exact in every degree `p` with `2p + 2 ≤ g`: its reduced homology, with
coefficients in any ring `k`, vanishes in the degrees `i = p - 1` with `2i + 4 ≤ g`. -/
theorem LinearMap.BilinForm.IsAlt.isWordExactAt_isHyperbolicList {B : LinearMap.BilinForm R M}
    (hB : B.IsAlt) [B.IsPerfPair] (hp : 2 * (2 * p + 2) ≤ Module.finrank R M) :
    IsWordExactAt k {l : List (M × M) | B.IsHyperbolicList l} p := by
  have : Module.Finite R M := LinearMap.finite_of_injective_of_rank_lt_aleph0 B
    (LinearMap.IsPerfPair.bijective_left B).injective
    (Cardinal.toNat_pos.1 (by omega : 0 < Module.finrank R M)).2
  obtain ⟨g, b, hb⟩ := hB.exists_basis_toMatrix_eq_J_of_isPerfPair
  let e : B.IsometryEquiv (toBilin' (J (Fin g) R)) :=
    b.isometryEquivOfToMatrixEq (Pi.basisFun R _) (by
      rw [hb, LinearMap.BilinForm.toMatrix_basisFun, LinearMap.BilinForm.toMatrix'_toBilin'])
  have hS : HasHyperbolicRank B ⊤ g :=
    ⟨e.symm.toLinearEquiv, e.toLinearEquiv, fun _ ↦ Submodule.mem_top, by simp,
      fun x _ y _ ↦ by simp⟩
  rw [Module.finrank_eq_two_mul_card_of_basis_sum b, Fintype.card_fin] at hp
  convert hS.isWordExactAt_hyperbolic k hB (p := p) (by omega) using 1
  ext l
  have h0 (hl : B.IsHyperbolicList l) (a) (ha : a ∈ l) : a.2 ≠ 0 := fun h ↦ by
    simpa [h] using (LinearMap.BilinForm.isHyperbolicList_iff.1 hl).1 a ha
  refine ⟨fun hl ↦ ⟨(isMixedList_iff_isHyperbolicList (h0 hl)).2 ⟨by simp, hl⟩, h0 hl⟩,
    fun hl ↦ ((isMixedList_iff_isHyperbolicList hl.2).1 hl.1).2⟩

/-- **Acyclicity of the complex of hyperbolic sequences in `R^{2g}`.** Over a principal ideal domain
`R`, such as `ℤ`, the hyperbolic lists of the standard symplectic form on `R^{2g}` are exact in
every degree `p` with `2p + 2 ≤ g`. The symplectic group `Sp_{2g}(R)` acts on this complex,
transitively on the lists of each length. -/
theorem TauCeti.isWordExactAt_isHyperbolicList_toBilin'_J (l : Type*) [Fintype l] [DecidableEq l]
    (hp : 2 * p + 2 ≤ Fintype.card l) :
    IsWordExactAt k {x : List ((l ⊕ l → R) × (l ⊕ l → R)) |
      (toBilin' (J l R)).IsHyperbolicList x} p := by
  refine (isAlt_toBilin'_J l R).isWordExactAt_isHyperbolicList k ?_
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum]
  omega
