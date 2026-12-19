/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Topology.UniformSpace.Defs
public import TauCeti.AlgebraicTopology.AlexanderSpanier.Relative
import TauCeti.Algebra.Homology.ModuleCat.QuasiIso
import TauCeti.AlgebraicTopology.AlexanderSpanier.Homotopy
import TauCeti.Topology.UniformSpace.Compact

/-!
# Excision in Alexander–Spanier cohomology

Let `A` and `B` be subsets of a topological space `X`. The inclusion `B → X` is a map of pairs
`(B, B ∩ A) → (X, A)`, so it restricts relative Alexander–Spanier cochains of `(X, A)` to relative
cochains of `(B, B ∩ A)`. This is the **excision map**
`C^*(X, A; M) ⟶ C^*(B, B ∩ A; M)` (`TauCeti.AlexanderSpanier.excisionMap`); in this file the
subset `B ∩ A` of `B` is written `B ↓∩ A`.

The excision map is an isomorphism of cochain complexes when `B ∩ A` is closed in `B` and the
interiors of `A` and `B` cover `X` (`TauCeti.AlexanderSpanier.isIso_excisionMap`); this holds in
particular when `A` is closed. It therefore induces isomorphisms `H^n(X, A; M) ≅ H^n(B, B ∩ A; M)`
of relative Alexander–Spanier cohomology (`TauCeti.AlexanderSpanier.excisionIso`). The two halves
hold separately, each under one of the two hypotheses.

* It is injective in every degree as soon as `interior A ∪ interior B = X`
  (`TauCeti.AlexanderSpanier.excisionMap_f_injective`). A function `φ` on `X^{n+1}` whose
  restrictions to `A^{n+1}` and to `B^{n+1}` are locally zero is locally zero, since every point of
  `X` has `A` or `B` as a neighbourhood and being locally zero is a local property
  (`TauCeti.AlexanderSpanier.isLocallyZero_of_forall_nhds`).
* It is surjective in every degree as soon as `B ∩ A` is closed in `B`
  (`TauCeti.AlexanderSpanier.excisionMap_f_surjective`). If `ψ` is a function on `B^{n+1}` whose
  restriction to `(B ∩ A)^{n+1}` is locally zero, then the function on `X^{n+1}` equal to `ψ` on the
  tuples of points of `B` that are not all in `A`, and to `0` elsewhere, vanishes on `A^{n+1}` and
  differs from `ψ` on `B^{n+1}` only on `(B ∩ A)^{n+1}`. Near a point of `B ∩ A` that difference is
  zero on small tuples because `ψ` is locally zero there, and a point of `B` outside `A` has a
  neighbourhood in `B` that misses `B ∩ A`.

Unlike singular cochains, Alexander–Spanier cochains need no subdivision here: the isomorphism
holds already for the cochain complexes.

## Closed covers

For a cover `X = A ∪ B` by two closed sets the interiors need not cover `X`, and the excision map
need not be injective: a cochain may vanish near `A` on tuples of points of `A` and on tuples of
points of `B`, but not on small tuples mixing points of `A \ B` and `B \ A` near `A ∩ B`. It is
still a quasi-isomorphism when `X` is a uniform space and `A ∩ B` is compact, for instance when `X`
is a compact metric space (`TauCeti.AlexanderSpanier.quasiIso_excisionMap_of_isClosed`), so it
induces isomorphisms `H^n(X, A; M) ≅ H^n(B, B ∩ A; M)`
(`TauCeti.AlexanderSpanier.excisionIsoOfIsClosed`).

The excision map is still surjective, so it suffices that its kernel is acyclic. Let `φ` be a
relative cocycle of `(X, A)` vanishing on tuples of points of `A` and locally zero on `B`. Choose a
map `ρ : X → X`, not necessarily continuous, that preserves `A` and `B`, sends the points near any
point of `X` into `A` or into `B`, and is close to the identity relative to `φ`
(`IsCompact.exists_mapsTo_mapsTo_forall_exists_nhds`); near `A ∩ B` it sends points into `A ∩ B`.
Then `φ ∘ ρ` is locally zero. The prism `P φ` between `ρ` and the
identity (`TauCeti.AlexanderSpanier.prism`) satisfies `φ = δ (P φ) + P (δφ) + φ ∘ ρ`, it vanishes
on tuples of points of `A` and is locally zero on `B`, and `P (δφ)` is locally zero. So `φ` is the
coboundary of `P φ` in the kernel, up to a locally zero function. Spanier deduces excision for
closed pairs from tautness instead.

## References

* E. H. Spanier, *Algebraic Topology*, McGraw–Hill, 1966, Chapter 6, Sections 6.4–6.6.
-/

public section

noncomputable section

open CategoryTheory Topology
open scoped Set.Notation

universe w u v

namespace TauCeti.AlexanderSpanier

section Topological

variable (R : Type w) [Ring R] {X : Type u} [TopologicalSpace X] (M : Type v) [AddCommGroup M]
  [Module R M] (A B : Set X)

/-- The **excision map** `C^*(X, A; M) ⟶ C^*(B, B ∩ A; M)`: the restriction of relative
Alexander–Spanier cochains along the map of pairs `(B, B ∩ A) → (X, A)` given by the inclusion of
`B`. -/
abbrev excisionMap : relativeCochainComplex R M A ⟶ relativeCochainComplex R M (B ↓∩ A) :=
  relativeCochainComplexMap R M A (B ↓∩ A) (ContinuousMap.subtypeVal B) fun _ h ↦ h

variable {R M A B}

/-- A relative cochain of `(X, A)` restricted to `(B, B ∩ A)` by the excision map, viewed as an
absolute cochain of `B`, is the restriction to `B` of the underlying absolute cochain of `X`. -/
lemma relativeCochainComplexι_f_excisionMap_f_apply (n : ℕ)
    (c : (relativeCochainComplex R M A).X n) :
    ((relativeCochainComplexι R M (B ↓∩ A)).f n).hom (((excisionMap R M A B).f n).hom c) =
      ((restriction R M B).f n).hom (((relativeCochainComplexι R M A).f n).hom c) :=
  relativeCochainComplexι_f_relativeCochainComplexMap_f_apply R M A _ _ _ n c

/-- A relative cochain `c` of `(X, A)` represented by a function `φ` on `X^{n+1}` lies in the
kernel of the excision map exactly when the restriction of `φ` to `B^{n+1}` is locally zero. -/
lemma excisionMap_f_eq_zero_iff {n : ℕ} {c : (relativeCochainComplex R M A).X n}
    {φ : (Fin (n + 1) → X) → M}
    (hφ : ((relativeCochainComplexι R M A).f n).hom c = cochainClass R X M n φ) :
    ((excisionMap R M A B).f n).hom c = 0 ↔
      IsLocallyZero fun y : Fin (n + 1) → B ↦ φ (Subtype.val ∘ y) := by
  rw [← map_eq_zero_iff _ (relativeCochainComplexι_f_injective R M (B ↓∩ A) n),
    relativeCochainComplexι_f_excisionMap_f_apply, hφ, restriction_f_cochainClass,
    cochainClass_eq_zero_iff]

/-- The excision map is injective in degree `n` as soon as every function on `X^{n+1}` whose
restrictions to `A^{n+1}` and to `B^{n+1}` are locally zero is itself locally zero. -/
private lemma excisionMap_f_injective_of_isLocallyZero {n : ℕ}
    (h : ∀ φ : (Fin (n + 1) → X) → M,
      (IsLocallyZero fun y : Fin (n + 1) → A ↦ φ (Subtype.val ∘ y)) →
      (IsLocallyZero fun y : Fin (n + 1) → B ↦ φ (Subtype.val ∘ y)) → IsLocallyZero φ) :
    Function.Injective ((excisionMap R M A B).f n).hom := by
  refine (injective_iff_map_eq_zero _).2 fun c hc ↦ ?_
  obtain ⟨φ, hφ⟩ := cochainClass_surjective n (((relativeCochainComplexι R M A).f n).hom c)
  have hφA : IsLocallyZero fun y : Fin (n + 1) → A ↦ φ (Subtype.val ∘ y) :=
    mem_range_relativeCochainComplexι_f_iff.1 (hφ ▸ LinearMap.mem_range_self _ c)
  refine relativeCochainComplexι_f_injective R M A n ?_
  rw [map_zero, ← hφ, cochainClass_eq_zero_iff]
  exact h φ hφA ((excisionMap_f_eq_zero_iff hφ.symm).1 hc)

/-- The excision map is **injective** in every degree when the interiors of `A` and `B` cover
`X`: a relative cochain of `(X, A)` whose restriction to `B` is locally zero on `B` is itself
locally zero. -/
theorem excisionMap_f_injective (hAB : interior A ∪ interior B = Set.univ) (n : ℕ) :
    Function.Injective ((excisionMap R M A B).f n).hom :=
  excisionMap_f_injective_of_isLocallyZero fun _ hφA hφB ↦ isLocallyZero_of_forall_nhds fun x ↦ by
    have hx : x ∈ interior A ∪ interior B := hAB ▸ Set.mem_univ x
    rcases hx with hx | hx
    · exact ⟨A, mem_interior_iff_mem_nhds.1 hx, hφA⟩
    · exact ⟨B, mem_interior_iff_mem_nhds.1 hx, hφB⟩

/-- The excision map is **surjective** in every degree when `B ∩ A` is closed in `B`: every
relative cochain of `(B, B ∩ A)` is the restriction of a cochain of `X` that vanishes on
`A^{n+1}`. -/
theorem excisionMap_f_surjective (hA : IsClosed (B ↓∩ A)) (n : ℕ) :
    Function.Surjective ((excisionMap R M A B).f n).hom := by
  classical
  intro c'
  obtain ⟨ψ, hψ⟩ :=
    cochainClass_surjective n (((relativeCochainComplexι R M (B ↓∩ A)).f n).hom c')
  have hψA : IsLocallyZero fun y : Fin (n + 1) → (B ↓∩ A) ↦ ψ (Subtype.val ∘ y) :=
    mem_range_relativeCochainComplexι_f_iff.1 (hψ ▸ LinearMap.mem_range_self _ c')
  -- The extension of `ψ` by zero, made to vanish on the tuples of points of `A`.
  let φ : (Fin (n + 1) → X) → M := fun y ↦
    if h : (∀ i, y i ∈ B) ∧ ¬ ∀ i, y i ∈ A then ψ fun i ↦ ⟨y i, h.1 i⟩ else 0
  have hφA : (fun y : Fin (n + 1) → A ↦ φ (Subtype.val ∘ y)) = 0 :=
    funext fun y ↦ by simp [φ]
  obtain ⟨c, hc⟩ := (mem_range_relativeCochainComplexι_f_iff (R := R)).2
    (hφA ▸ isLocallyZero_zero)
  refine ⟨c, relativeCochainComplexι_f_injective R M _ n ?_⟩
  rw [relativeCochainComplexι_f_excisionMap_f_apply, hc, ← hψ, restriction_f_cochainClass,
    cochainClass_eq_cochainClass_iff, isLocallyZero_iff]
  intro b
  by_cases hb : (b : X) ∈ A
  · obtain ⟨V, hV, hψV⟩ := isLocallyZero_iff.1 hψA ⟨b, hb⟩
    obtain ⟨U, hU, hUV⟩ := (mem_nhds_subtype _ _ V).1 hV
    refine ⟨U, hU, fun y hy ↦ ?_⟩
    by_cases hyA : ∀ i, (y i : X) ∈ A
    · have hψy : ψ y = 0 := hψV (fun i ↦ ⟨y i, hyA i⟩) fun i ↦ hUV (hy i)
      simp [φ, hyA, hψy]
    · simp [φ, not_forall.1 hyA]
  · refine ⟨_, hA.isOpen_compl.mem_nhds hb, fun y hy ↦ ?_⟩
    have hyA : ∃ i, (y i : X) ∉ A := ⟨0, hy 0⟩
    simp [φ, hyA]

/-- In degree zero the excision map is injective as soon as `A ∪ B = X`: a function on points
that vanishes on `A` and on `B` vanishes. -/
private lemma excisionMap_f_zero_injective (hAB : A ∪ B = Set.univ) :
    Function.Injective ((excisionMap R M A B).f 0).hom :=
  excisionMap_f_injective_of_isLocallyZero fun φ hφA hφB ↦
    -- A one-element tuple of points of `X` is a constant tuple of points of `A` or of `B`.
    isLocallyZero_iff.2 fun _ ↦ ⟨Set.univ, Filter.univ_mem, fun y _ ↦ by
      have hy : y = fun _ ↦ y 0 := funext fun i ↦ by rw [Subsingleton.elim (α := Fin 1) i 0]
      rcases (hAB ▸ Set.mem_univ (y 0) : y 0 ∈ A ∪ B) with h | h
      · rw [hy]
        exact hφA.apply_const ⟨y 0, h⟩
      · rw [hy]
        exact hφB.apply_const ⟨y 0, h⟩⟩

/-- **Excision for Alexander–Spanier cochains.** If `B ∩ A` is closed in `B` (for instance, if `A`
is closed) and the interiors of `A` and `B` cover `X`, restriction along the inclusion
`(B, B ∩ A) → (X, A)` is an isomorphism of relative cochain complexes
`C^*(X, A; M) ≅ C^*(B, B ∩ A; M)`. -/
theorem isIso_excisionMap (hA : IsClosed (B ↓∩ A)) (hAB : interior A ∪ interior B = Set.univ) :
    IsIso (excisionMap R M A B) :=
  have (n : ℕ) : IsIso ((excisionMap R M A B).f n) :=
    (ConcreteCategory.isIso_iff_bijective _).2
      ⟨excisionMap_f_injective hAB n, excisionMap_f_surjective hA n⟩
  HomologicalComplex.Hom.isIso_of_components _

variable (R M) in
/-- **Excision in Alexander–Spanier cohomology.** If `B ∩ A` is closed in `B` (for instance, if
`A` is closed) and the interiors of `A` and `B` cover `X`, restriction along the inclusion
`(B, B ∩ A) → (X, A)` is an isomorphism `H^n(X, A; M) ≅ H^n(B, B ∩ A; M)`. -/
def excisionIso (hA : IsClosed (B ↓∩ A)) (hAB : interior A ∪ interior B = Set.univ) (n : ℕ) :
    relativeCohomology R M A n ≅ relativeCohomology R M (B ↓∩ A) n :=
  have := isIso_excisionMap (R := R) (M := M) hA hAB
  asIso (HomologicalComplex.homologyMap (excisionMap R M A B) n)

variable (R M) in
/-- The excision isomorphism is the map induced in relative cohomology by the excision map. -/
@[simp]
lemma excisionIso_hom (hA : IsClosed (B ↓∩ A)) (hAB : interior A ∪ interior B = Set.univ)
    (n : ℕ) :
    (excisionIso R M hA hAB n).hom = HomologicalComplex.homologyMap (excisionMap R M A B) n :=
  (rfl)

end Topological

section Uniform

variable {R : Type w} [Ring R] {X : Type u} [UniformSpace X] {M : Type v} [AddCommGroup M]
  [Module R M] {A B : Set X}

/-- The cochain step of excision for a closed cover `X = A ∪ B` with `A ∩ B` compact. Let `φ` be a
function on `(m + 2)`-tuples with locally zero coboundary, vanishing on the tuples of points of `A`
and locally zero on `B`. Then `φ` is the coboundary of a function `ψ` with the same two properties,
up to a locally zero function.

Take `ψ` to be the prism `P φ` between a near retraction `ρ` preserving `A` and `B` and the
identity. By the prism identity `δ (P φ) - φ = -(P (δ φ) + φ ∘ ρ)`, and both terms on the right are
locally zero because `ρ` sends the tuples of points near any point into `A` or into `B`. -/
private lemma exists_isLocallyZero_coboundary_sub (hC : IsCompact (A ∩ B)) (hA : IsClosed A)
    (hB : IsClosed B) (hAB : A ∪ B = Set.univ) {m : ℕ} {φ : (Fin (m + 2) → X) → M}
    (hδ : IsLocallyZero fun y : Fin (m + 3) → X ↦
      ∑ i : Fin (m + 3), (-1 : ℤ) ^ (i : ℕ) • φ (y ∘ Fin.succAbove i))
    (hφA : ∀ y : Fin (m + 2) → X, (∀ i, y i ∈ A) → φ y = 0)
    (hφB : IsLocallyZero fun y : Fin (m + 2) → B ↦ φ (Subtype.val ∘ y)) :
    ∃ ψ : (Fin (m + 1) → X) → M, (∀ y : Fin (m + 1) → X, (∀ i, y i ∈ A) → ψ y = 0) ∧
      (IsLocallyZero fun y : Fin (m + 1) → B ↦ ψ (Subtype.val ∘ y)) ∧
      IsLocallyZero ((fun y : Fin (m + 2) → X ↦
        ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • ψ (y ∘ Fin.succAbove i)) - φ) := by
  -- Neighbourhoods `G p` on which `δφ` vanishes and, for `p ∈ B`, on whose points of `B` the
  -- function `φ` vanishes.
  have hG (p : X) : ∃ G ∈ 𝓝 p, (∀ y : Fin (m + 3) → X, (∀ i, y i ∈ G) →
      ∑ i : Fin (m + 3), (-1 : ℤ) ^ (i : ℕ) • φ (y ∘ Fin.succAbove i) = 0) ∧
      (p ∈ B → ∀ y : Fin (m + 2) → X, (∀ i, y i ∈ G ∩ B) → φ y = 0) := by
    obtain ⟨W, hW, hWδ⟩ := isLocallyZero_iff.1 hδ p
    by_cases hp : p ∈ B
    · obtain ⟨T, hT, hφT⟩ := isLocallyZero_iff.1 hφB ⟨p, hp⟩
      obtain ⟨T', hT', hT'T⟩ := (mem_nhds_subtype B ⟨p, hp⟩ T).1 hT
      exact ⟨W ∩ T', Filter.inter_mem hW hT', fun y hy ↦ hWδ y fun i ↦ (hy i).1,
        fun _ y hy ↦ hφT (fun i ↦ ⟨y i, (hy i).2⟩) fun i ↦ hT'T (hy i).1.2⟩
    · exact ⟨W, hW, hWδ, fun h ↦ (hp h).elim⟩
  choose G hG hGδ hGB using hG
  obtain ⟨ρ, hρA, hρB, hρ⟩ := hC.exists_mapsTo_mapsTo_forall_exists_nhds hA hB hAB hG
  refine ⟨prism ℤ M ρ id m φ, fun y hy ↦ prism_apply_eq_zero_of_mapsTo hρA (Set.mapsTo_id A) hφA hy,
    isLocallyZero_iff.2 fun b ↦ ?_, ?_⟩
  · -- Near a point of `B`, the prism tuples of points of `B` have entries in `G p ∩ B`.
    obtain ⟨p, V, hV, hVG, hρV, -, hbB⟩ := hρ b
    refine ⟨Subtype.val ⁻¹' V, continuous_subtypeVal.continuousAt.preimage_mem_nhds hV,
      fun y hy ↦ ?_⟩
    exact prism_apply_eq_zero_of_mapsTo (B := V ∩ B) (A := G p ∩ B)
      (fun x hx ↦ ⟨hρV hx.1, hρB hx.2⟩) (fun x hx ↦ ⟨hVG hx.1, hx.2⟩) (hGB p (hbB b.property).1)
      fun i ↦ ⟨hy i, (y i).property⟩
  · have hP : IsLocallyZero (prism ℤ M ρ id (m + 1) fun y : Fin (m + 3) → X ↦
        ∑ i : Fin (m + 3), (-1 : ℤ) ^ (i : ℕ) • φ (y ∘ Fin.succAbove i)) :=
      isLocallyZero_prism fun x ↦ by
        obtain ⟨p, V, hV, hVG, hρV, -⟩ := hρ x
        refine ⟨V, hV, fun y hy ↦ hGδ p y fun i ↦ ?_⟩
        rcases hy i with ⟨z, hz, hzy⟩ | ⟨z, hz, hzy⟩ <;> rw [← hzy]
        exacts [hρV hz, hVG hz]
    have hρφ : IsLocallyZero fun y : Fin (m + 2) → X ↦ φ (ρ ∘ y) := isLocallyZero_iff.2 fun x ↦ by
      obtain ⟨p, V, hV, -, hρV, hxA, hxB⟩ := hρ x
      refine ⟨V, hV, fun y hy ↦ ?_⟩
      rcases (hAB ▸ Set.mem_univ x : x ∈ A ∪ B) with hx | hx
      · exact hφA _ fun i ↦ (hxA hx).2 (hy i)
      · exact hGB p (hxB hx).1 _ fun i ↦ ⟨hρV (hy i), (hxB hx).2 (hy i)⟩
    convert (hP.add hρφ).smul (-1 : ℤ) using 1
    funext y
    have key := coboundary_prism_add_prism_coboundary_apply (R := ℤ) ρ id φ y
    rw [Function.id_comp] at key
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, neg_one_smul]
    rw [← sub_eq_zero] at key ⊢
    refine Eq.trans ?_ key
    abel

/-- The cochain form of excision for a closed cover `X = A ∪ B` with `A ∩ B` compact: a relative
cocycle of `(X, A)` of positive degree whose restriction to `(B, B ∩ A)` vanishes is the coboundary
of a relative cochain whose restriction vanishes. That is, the kernel of the excision map is
acyclic in positive degrees. -/
private lemma exists_excisionMap_f_eq_zero_d_eq (hC : IsCompact (A ∩ B)) (hA : IsClosed A)
    (hB : IsClosed B) (hAB : A ∪ B = Set.univ) {m : ℕ}
    (c : (relativeCochainComplex R M A).X (m + 1))
    (hc : ((excisionMap R M A B).f (m + 1)).hom c = 0)
    (hdc : ((relativeCochainComplex R M A).d (m + 1) (m + 2)).hom c = 0) :
    ∃ e, ((excisionMap R M A B).f m).hom e = 0 ∧
      ((relativeCochainComplex R M A).d m (m + 1)).hom e = c := by
  obtain ⟨φ, hφ, hφA⟩ := exists_relativeCochainComplexι_f_eq_cochainClass_of_isClosed hA c
  have hφB : IsLocallyZero fun y : Fin (m + 2) → B ↦ φ (Subtype.val ∘ y) :=
    (excisionMap_f_eq_zero_iff hφ).1 hc
  have hδ : IsLocallyZero fun y : Fin (m + 3) → X ↦
      ∑ i : Fin (m + 3), (-1 : ℤ) ^ (i : ℕ) • φ (y ∘ Fin.succAbove i) := by
    rw [← cochainClass_eq_zero_iff (R := R), ← cochainComplex_d_cochainClass, ← hφ,
      HomologicalComplex.Hom.comm_apply, hdc, map_zero]
  obtain ⟨ψ, hψA, hψB, hψ⟩ := exists_isLocallyZero_coboundary_sub hC hA hB hAB hδ hφA hφB
  obtain ⟨e, he⟩ : cochainClass R X M m ψ ∈
      LinearMap.range ((relativeCochainComplexι R M A).f m).hom :=
    mem_range_relativeCochainComplexι_f_iff.2 <| isLocallyZero_iff.2 fun _ ↦
      ⟨Set.univ, Filter.univ_mem, fun y _ ↦ hψA _ fun i ↦ (y i).property⟩
  refine ⟨e, (excisionMap_f_eq_zero_iff he).2 hψB,
    relativeCochainComplexι_f_injective R M A (m + 1) ?_⟩
  rwa [← HomologicalComplex.Hom.comm_apply, he, cochainComplex_d_cochainClass, hφ,
    cochainClass_eq_cochainClass_iff]

variable (R M) in
/-- **Excision for closed covers, on cochains.** Let `X = A ∪ B` be a uniform space covered by two
closed sets whose intersection is compact, for instance a compact metric space covered by two
closed sets. Then the excision map `C^*(X, A; M) ⟶ C^*(B, B ∩ A; M)` is a quasi-isomorphism.

Unlike the case where the interiors of `A` and `B` cover `X`, the excision map need not be an
isomorphism of cochain complexes here. -/
theorem quasiIso_excisionMap_of_isClosed (hC : IsCompact (A ∩ B)) (hA : IsClosed A)
    (hB : IsClosed B) (hAB : A ∪ B = Set.univ) : QuasiIso (excisionMap R M A B) where
  quasiIsoAt n := by
    have hsurj := excisionMap_f_surjective (R := R) (M := M) (A := A) (B := B)
      (hA.preimage continuous_subtypeVal)
    -- Every cocycle of `(B, B ∩ A)` lifts to a relative cocycle of `(X, A)`: lift it to a relative
    -- cochain `c`, and correct `c` by a cochain `e` with `d e = d c` whose restriction vanishes.
    have hcyc (y : (relativeCochainComplex R M (B ↓∩ A)).X n)
        (hy : (relativeCochainComplex R M (B ↓∩ A)).d n (n + 1) y = 0) :
        ∃ x, (relativeCochainComplex R M A).d n (n + 1) x = 0 ∧
          ((excisionMap R M A B).f n).hom x = y := by
      obtain ⟨c, rfl⟩ := hsurj n y
      obtain ⟨e, he, hde⟩ := exists_excisionMap_f_eq_zero_d_eq hC hA hB hAB
        ((relativeCochainComplex R M A).d n (n + 1) c)
        (by rw [← HomologicalComplex.Hom.comm_apply]; exact hy)
        (HomologicalComplex.d_comp_d_apply _ _ _ _ c)
      exact ⟨c - e, by rw [map_sub, hde, sub_self], by rw [map_sub, he, sub_zero]⟩
    cases n with
    | zero =>
      rw [HomologicalComplex.moduleCat_quasiIsoAt_iff _ (p := 0) (m := 0 + 1) (by simp) (by simp)]
      refine ⟨fun y hy ↦ ?_, fun x _ b hb ↦ ⟨0, ?_⟩⟩
      · obtain ⟨x, hx, rfl⟩ := hcyc y hy
        exact ⟨x, hx, 0, by simp⟩
      · -- In degree zero there are no coboundaries, and the excision map is injective.
        have hd : (relativeCochainComplex R M (B ↓∩ A)).d 0 0 = 0 :=
          (relativeCochainComplex R M (B ↓∩ A)).shape 0 0 (by simp)
        rw [hd] at hb
        have hx0 : x = 0 := excisionMap_f_zero_injective hAB (by simpa using hb.symm)
        rw [hx0, map_zero]
    | succ m =>
      rw [HomologicalComplex.moduleCat_quasiIsoAt_iff _ (p := m) (m := m + 1 + 1) (by simp)
        (by simp)]
      refine ⟨fun y hy ↦ ?_, fun x hx b hb ↦ ?_⟩
      · obtain ⟨x, hx, rfl⟩ := hcyc y hy
        exact ⟨x, hx, 0, by simp⟩
      · -- Lift `b` to `b'`; then `x - d b'` is a relative cocycle whose restriction vanishes.
        obtain ⟨b', rfl⟩ := hsurj m b
        obtain ⟨e, -, hde⟩ := exists_excisionMap_f_eq_zero_d_eq hC hA hB hAB
          (x - (relativeCochainComplex R M A).d m (m + 1) b')
          (by rw [map_sub, ← HomologicalComplex.Hom.comm_apply, hb, sub_self])
          (by rw [map_sub, hx, HomologicalComplex.d_comp_d_apply, sub_self])
        exact ⟨e + b', by rw [map_add, hde, sub_add_cancel]⟩

variable (R M) in
/-- **Excision for closed covers.** Let `X = A ∪ B` be a uniform space covered by two closed sets
whose intersection is compact, for instance a compact metric space covered by two closed sets.
Restriction along the inclusion `(B, B ∩ A) → (X, A)` is an isomorphism
`H^n(X, A; M) ≅ H^n(B, B ∩ A; M)`. -/
def excisionIsoOfIsClosed (hC : IsCompact (A ∩ B)) (hA : IsClosed A) (hB : IsClosed B)
    (hAB : A ∪ B = Set.univ) (n : ℕ) :
    relativeCohomology R M A n ≅ relativeCohomology R M (B ↓∩ A) n :=
  have := quasiIso_excisionMap_of_isClosed R M hC hA hB hAB
  asIso (HomologicalComplex.homologyMap (excisionMap R M A B) n)

variable (R M) in
/-- The excision isomorphism for a closed cover is the map induced in relative cohomology by the
excision map. -/
@[simp]
lemma excisionIsoOfIsClosed_hom (hC : IsCompact (A ∩ B)) (hA : IsClosed A) (hB : IsClosed B)
    (hAB : A ∪ B = Set.univ) (n : ℕ) :
    (excisionIsoOfIsClosed R M hC hA hB hAB n).hom =
      HomologicalComplex.homologyMap (excisionMap R M A B) n :=
  (rfl)

end Uniform

end TauCeti.AlexanderSpanier
