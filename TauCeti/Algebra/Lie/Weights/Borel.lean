/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Character
public import Mathlib.Algebra.Lie.Weights.RootSystem
public import Mathlib.LinearAlgebra.LinearPMap
public import TauCeti.Algebra.Lie.Weights.Span
public import TauCeti.LinearAlgebra.RootSystem.Neg
public import TauCeti.LinearAlgebra.RootSystem.Positive
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.Dual
import TauCeti.Algebra.Lie.InvariantForm.Basic
import TauCeti.Algebra.Lie.Quotient
import TauCeti.Algebra.Lie.Subalgebra.Complement
import TauCeti.Algebra.Lie.Submodule.Finrank
import TauCeti.Algebra.Lie.Weights.Root.String
import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# The nilradicals and the Borel subalgebra of a positive system

Let `L` be a finite-dimensional Lie algebra with non-degenerate Killing form over a field of
characteristic zero, and let `H` be a splitting Cartan subalgebra, so that
`LieAlgebra.IsKilling.rootSystem H` is the root system of `L` relative to `H`. A base `b` of that
root system singles out the positive roots, and this file builds the three subalgebras the base
determines: the positive nilradical `n⁺ = ⨁_{α > 0} Lα`, the negative nilradical
`n⁻ = ⨁_{α < 0} Lα`, and the Borel subalgebra `𝔟 = H + n⁺`.

Everything rests on one observation, isolated as `TauCeti.rootSpaceSubalgebra`: a special closed
set `S` of roots spans a Lie subalgebra, because `⁅Lα, Lβ⁆ ≤ L(α + β)`. Being closed under sums is
what puts the bracket back in the span when `α + β` is a root, and containing no opposite pair is
what rules out `α + β = 0`, whose weight space is the Cartan subalgebra rather than a root space.
The positive roots and the negative roots are two such sets, by the additivity of the height
function.

## Main definitions

* `TauCeti.rootSpaceSpan H S`: the `H`-submodule of `L` spanned by the root spaces indexed by a set
  `S` of roots, the instance of `TauCeti.genWeightSpaceSpan` at `M = L`.
* `TauCeti.IsSpecialClosedRootSet H S`: `S` is stable under those sums of its members that are
  again roots, and contains no root together with its negative.
* `TauCeti.rootSpaceSubalgebra H S hS`: the span of a special closed set of roots, as a Lie
  subalgebra.
* `TauCeti.positiveNilradical H b`, `TauCeti.negativeNilradical H b`: the nilradicals `n⁺` and `n⁻`
  of the positive system determined by a base `b`.
* `TauCeti.borelSubalgebra H b`: the Borel subalgebra `𝔟 = H + n⁺`.
* `TauCeti.negativeNilradicalBasis H b`: a basis of `n⁻` indexed by the positive roots, whose
  vector of index `α` is a root vector of weight `-α`.
* `TauCeti.borelQuotientBasis H b`: the basis of the `𝔟`-module `L/𝔟` made of the classes of the
  vectors of `TauCeti.negativeNilradicalBasis H b`.
* `TauCeti.borelCharacter H b lam`: the character `h + n ↦ lam h` of `𝔟`, for a linear form `lam`
  on `H`.

## Main results

* `TauCeti.rootSpaceSpan_le_iff` and `TauCeti.rootSpaceSubalgebra_le_iff` are the universal property
  of the span: it is contained in a given submodule, resp. Lie subalgebra, exactly when each of the
  root spaces it is spanned by is. `TauCeti.positiveNilradical_le_iff` and
  `TauCeti.negativeNilradical_le_iff` are its two specialisations to the nilradicals.
* `TauCeti.mem_positiveNilradical_of_mem_rootSpace` and
  `TauCeti.mem_negativeNilradical_of_mem_rootSpace` say the nilradicals contain the root spaces
  they are built from.
* `TauCeti.rootSpace_induction_of_mem_posRoots` and `TauCeti.rootSpace_induction_of_mem_negRoots`: a
  property that is closed under brackets passes from the root spaces of the simple roots, or of
  their negatives, to those of the positive, or negative, roots.
* `RootPairing.Base.positiveNilradical_eq_lieSpan_of_mem_rootSpace` and
  `RootPairing.Base.negativeNilradical_eq_lieSpan_of_mem_rootSpace`: nonzero vectors in the root
  spaces of the simple roots, or of their negatives, generate the positive, or negative, nilradical.
* `TauCeti.positiveNilradical_map_neg` and `TauCeti.negativeNilradical_map_neg`: passing to the
  opposite base, the image of `b` under the automorphism `-1` of the root system, exchanges the two
  nilradicals.
* `TauCeti.lie_mem_rootSpaceSpan`: the span of a set `S` of roots is stable under the bracket with
  the span of the weight spaces at a set `T` of weights when the root spaces at the sums of
  members of `T` and of `S` lie in the span of `S`.
* `TauCeti.finrank_rootSpaceSpan`: the span of the root spaces of a set `S` of roots has
  dimension `#S`.
* `TauCeti.rootSpace_add_le_rootSpaceSpan_of_forall`: the root space at a nonzero sum `γ + δ` of
  two roots lies in the span of the root spaces of `S` when every root equal to `γ + δ` is in `S`.
* `TauCeti.neg_mem_posRoots_of_mem_negRoots` and `TauCeti.neg_mem_negRoots_of_mem_posRoots` say
  that negation exchanges negative and positive roots.
* `TauCeti.killingForm_eq_zero_of_mem_posRoots`: positive root spaces are Killing-orthogonal.
* `TauCeti.exists_nat_root_apply_of_mem_posRoots` and
  `TauCeti.exists_nat_root_apply_eq_neg_of_mem_negRoots`: an element of `H` on which every simple
  root takes a natural value takes a natural value on every positive root, and the negative of a
  natural value on every negative root.
* `TauCeti.sum_root_eq_sum_posRootsFinset` splits a sum over all roots into its positive-root
  terms and their negatives.
* `TauCeti.inv_four_smul_sum_weight_eq_inv_two_smul_sum_posRoots` regroups `(1 / 4)` times a sum
  over all weights of `chi h • c chi`, for an odd function `c` of the weight, as `(1 / 2)` times
  the sum over the positive roots.
* `TauCeti.borelSubalgebra_eq_sup`: the Borel subalgebra is the join `H ⊔ n⁺`.
* `TauCeti.le_borelSubalgebra` and `TauCeti.positiveNilradical_le_borelSubalgebra` are the two
  inclusions `H ≤ 𝔟` and `n⁺ ≤ 𝔟`.
* `TauCeti.lie_mem_positiveNilradical_of_mem_borelSubalgebra`: `⁅𝔟, n⁺⁆ ≤ n⁺`, so `n⁺` is a Lie
  ideal of `𝔟`.
* `TauCeti.lie_mem_positiveNilradical_of_mem_borelSubalgebra_of_mem_borelSubalgebra`:
  `⁅𝔟, 𝔟⁆ ≤ n⁺`, since the Cartan subalgebra is abelian.
* `TauCeti.negativeNilradical_sup_borelSubalgebra_eq_top`: the triangular decomposition
  `L = n⁻ + (H + n⁺)`, as an equality of submodules.
* `TauCeti.exists_mem_negativeNilradical_add_mem_borelSubalgebra`: the corresponding elementwise
  decomposition.
* `TauCeti.disjoint_negativeNilradical_borelSubalgebra` and
  `TauCeti.isCompl_negativeNilradical_borelSubalgebra`: `n⁻ ∩ 𝔟 = 0`, so `L = n⁻ ⊕ 𝔟`.
* `TauCeti.disjoint_cartan_positiveNilradical`: `H ∩ n⁺ = 0`, so `𝔟 = H ⊕ n⁺`.
* `TauCeti.negativeNilradicalBasis_mem_rootSpace` and `TauCeti.lie_negativeNilradicalBasis`: the
  basis vector of index `α` lies in `L_{-α}`, so the Cartan subalgebra acts on it through `-α`.
* `TauCeti.borelQuotientBasis_apply` and `TauCeti.lie_borelQuotientBasis`: the basis vector of
  `L/𝔟` of index `α` is the class of a root vector of weight `-α`, so the Cartan subalgebra acts
  on it through `-α`.
* `TauCeti.borelCharacter_apply_of_mem_cartan` and
  `TauCeti.borelCharacter_apply_of_mem_positiveNilradical`: the character of weight `lam` is `lam`
  on `H` and vanishes on `n⁺`.
* `LinearMap.BilinForm.lieInvariant.apply_eq_zero_of_mem_rootSpaceSpan_of_neg_notMem`: an invariant
  form pairs the spans of the root spaces of `S` and `T` to zero if no root of `T` is the negative
  of a root of `S`.
* `LinearMap.BilinForm.lieInvariant.orthogonal_positiveNilradical_eq_borelSubalgebra`: **the
  orthogonal complement of `n⁺` is `𝔟`**, for every nondegenerate invariant form.

## Implementation notes

The nilradicals are built through `TauCeti.rootSpaceSpan`, which is valued in `LieSubmodule K H L`
rather than in `Submodule K L`: the root spaces are `H`-submodules by construction, so this records
for free that `⁅H, n⁺⁆ ≤ n⁺`, which is exactly what makes `H + n⁺` a subalgebra. Only the carrier
of a Lie subalgebra is a plain submodule, so the passage to `Submodule K L` happens at the last
moment, in `TauCeti.rootSpaceSubalgebra` and `TauCeti.borelSubalgebra`.

The inclusion `⁅Lα, Lβ⁆ ≤ L(α + β)` enters the file only through `TauCeti.lie_mem_rootSpaceSpan`.
The passage from simple to positive root spaces in `TauCeti.rootSpace_induction_of_mem_posRoots`
also needs the converse, that every element of `L(α + β)` is a bracket when `α`, `β` and `α + β` are
roots. This is `TauCeti.exists_mem_rootSpace_lie_eq`.

The two nilradicals are *not* obtained from one another by a symmetry of the base, Mathlib's
`RootPairing.Base` having no negation; instead both are instances of `TauCeti.rootSpaceSubalgebra`,
the negative case running the positive one through root negation, in the form of the self
reflection `P.reflectionPerm i i`.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §10.1, and §10
  for the generation of the positive roots by the simple ones.
-/

public section

namespace TauCeti

open _root_.LieAlgebra _root_.LieModule Module

universe u v

/-! ### Spans of root spaces -/

section RootSpaceSpan

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra]

/-- The `H`-submodule of `L` spanned by the root spaces indexed by a set `S` of roots: the weight
spaces of `L` itself at the weights the members of `S` name. -/
def rootSpaceSpan (S : Set H.root) : LieSubmodule K H L :=
  genWeightSpaceSpan H L ((fun α : H.root => (α : H → K)) '' S)

variable {H}

/-- A root space indexed by a member of `S` lies in the span of `S`. -/
theorem rootSpace_le_rootSpaceSpan {S : Set H.root} {α : H.root} (hα : α ∈ S) :
    rootSpace H (α : H → K) ≤ rootSpaceSpan H S :=
  genWeightSpace_le_genWeightSpaceSpan (Set.mem_image_of_mem _ hα)

/-- The span of the root spaces indexed by `S`, written as the supremum of those root spaces. -/
theorem rootSpaceSpan_eq_iSup (S : Set H.root) :
    rootSpaceSpan H S = ⨆ α : S, rootSpace H ((α : H.root) : H → K) := by
  refine le_antisymm (genWeightSpaceSpan_le_iff.mpr ?_) (iSup_le fun α => ?_)
  · rintro _ ⟨α, hα, rfl⟩
    exact le_iSup (fun β : S => rootSpace H ((β : H.root) : H → K)) ⟨α, hα⟩
  · exact rootSpace_le_rootSpaceSpan α.property

/-- Spans of root spaces are monotone in the indexing set. -/
theorem rootSpaceSpan_mono {S T : Set H.root} (h : S ⊆ T) :
    rootSpaceSpan H S ≤ rootSpaceSpan H T :=
  genWeightSpaceSpan_mono (Set.image_mono h)

/-- The span of the root spaces indexed by `S` is contained in an `H`-submodule exactly when each
of the root spaces it is spanned by is. -/
theorem rootSpaceSpan_le_iff {S : Set H.root} {N : LieSubmodule K H L} :
    rootSpaceSpan H S ≤ N ↔ ∀ α ∈ S, rootSpace H (α : H → K) ≤ N :=
  ⟨fun h _ hα => (rootSpace_le_rootSpaceSpan hα).trans h,
    fun h => genWeightSpaceSpan_le_iff.mpr (by rintro _ ⟨α, hα, rfl⟩; exact h α hα)⟩

/-- The span of the root spaces indexed by `S` is stable under the bracket with the span of the
weight spaces at a set `T` of weights, as soon as the root space at the sum of any member of `T`
and any member of `S` lies back inside it. Taking for `T` the weights of `S` itself, the span of
`S` is closed under the bracket. -/
theorem lie_mem_rootSpaceSpan {T : Set (H → K)} {S : Set H.root}
    (hS : ∀ χ ∈ T, ∀ β ∈ S, rootSpace H (χ + (β : H → K)) ≤ rootSpaceSpan H S)
    {x y : L} (hx : x ∈ genWeightSpaceSpan H L T) (hy : y ∈ rootSpaceSpan H S) :
    ⁅x, y⁆ ∈ rootSpaceSpan H S := by
  rw [genWeightSpaceSpan_eq_iSup] at hx
  rw [rootSpaceSpan_eq_iSup] at hy
  refine LieSubmodule.iSup_induction (motive := fun x => ⁅x, y⁆ ∈ rootSpaceSpan H S) _ hx
    (fun χ x hx => ?_) (by simp) (fun x z hx hz => by rw [add_lie]; exact add_mem hx hz)
  refine LieSubmodule.iSup_induction (motive := fun y => ⁅x, y⁆ ∈ rootSpaceSpan H S) _ hy
    (fun β y hy => ?_) (by simp) (fun y z hy hz => by rw [lie_add]; exact add_mem hy hz)
  exact hS χ χ.property β β.property (lie_mem_genWeightSpace_of_mem_genWeightSpace hx hy)

variable {Φ : LinearMap.BilinForm K L}

/-- An invariant form pairs the Cartan subalgebra and the root spaces to zero. -/
theorem _root_.LinearMap.BilinForm.lieInvariant.apply_eq_zero_of_mem_cartan_of_mem_rootSpaceSpan
    (hΦ : Φ.lieInvariant L) {S : Set H.root} {x y : L} (hx : x ∈ H)
    (hy : y ∈ rootSpaceSpan H S) : Φ x y = 0 := by
  have hx₀ : x ∈ rootSpace H (0 : H → K) := by
    rwa [rootSpace_zero_eq, LieSubalgebra.mem_toLieSubmodule]
  refine (hΦ.lieSubalgebra H).apply_eq_zero_of_mem_genWeightSpaceSpan_of_add_ne_zero
    (genWeightSpace_le_genWeightSpaceSpan (Set.mem_singleton _) hx₀) hy ?_
  rintro _ rfl _ ⟨β, -, rfl⟩
  rw [zero_add]
  exact H.isNonZero_coe_root β

/-- An invariant form pairs the root spaces and the Cartan subalgebra to zero. -/
theorem _root_.LinearMap.BilinForm.lieInvariant.apply_eq_zero_of_mem_rootSpaceSpan_of_mem_cartan
    (hΦ : Φ.lieInvariant L) {S : Set H.root} {x y : L} (hx : x ∈ rootSpaceSpan H S)
    (hy : y ∈ H) : Φ x y = 0 :=
  (LinearMap.BilinForm.lieInvariant_flip hΦ).apply_eq_zero_of_mem_cartan_of_mem_rootSpaceSpan hy hx

end RootSpaceSpan

/-! ### Special closed sets of roots -/

section TriangularDecomposition

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

variable (H) in
/-- A set `S` of roots is **special closed** when it is *closed*, that is stable under those sums
of its members that are again roots, and moreover contains no root together with its negative.

The second condition is what the first one alone does not give: without it the sum `α + (-α) = 0`
would contribute the zero weight space, which is the Cartan subalgebra and not a root space, and
the span of `S` would not be closed under the bracket. -/
structure IsSpecialClosedRootSet (S : Set H.root) : Prop where
  /-- A root that is the sum of two members of `S` is again a member of `S`. -/
  add_mem : ∀ α ∈ S, ∀ β ∈ S, ∀ k : H.root,
    (IsKilling.rootSystem H).root k =
      (IsKilling.rootSystem H).root α + (IsKilling.rootSystem H).root β → k ∈ S
  /-- No member of `S` has its negative in `S`. -/
  reflectionPerm_self_notMem : ∀ α ∈ S, (IsKilling.rootSystem H).reflectionPerm α α ∉ S

variable (H) in
/-- **The span of the root spaces of a set of roots has dimension the number of roots in it**,
each root space being a line and distinct root spaces being independent. -/
theorem finrank_rootSpaceSpan (S : Set H.root) : finrank K (rootSpaceSpan H S) = S.ncard := by
  classical
  have := Fintype.ofFinite S
  have hind : iSupIndep fun α : S ↦ (rootSpace H ((α : H.root) : H → K)).toSubmodule :=
    LieSubmodule.iSupIndep_toSubmodule.mpr <| (iSupIndep_genWeightSpace' K H L).comp
      (f := fun α : S ↦ ((α : H.root) : Weight K H L))
      (Subtype.val_injective.comp Subtype.val_injective)
  rw [← LieSubmodule.finrank_toSubmodule, rootSpaceSpan_eq_iSup, LieSubmodule.iSup_toSubmodule,
    finrank_iSup_eq_sum_finrank_of_iSupIndep hind]
  calc _ = ∑ _α : S, 1 := Finset.sum_congr rfl fun α _ ↦ (LieSubmodule.finrank_toSubmodule _).trans
        (IsKilling.finrank_rootSpace_eq_one ((α : H.root) : Weight K H L)
          (H.isNonZero_coe_root α))
    _ = S.ncard := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, ← Nat.card_coe_set_eq,
        Nat.card_eq_fintype_card]

/-- The root space at a sum `γ + δ` of two roots lies in the span of the root spaces of a set `S`
of roots as soon as `γ + δ` is nonzero and every root equal to `γ + δ` lies in `S`. -/
theorem rootSpace_add_le_rootSpaceSpan_of_forall {S : Set H.root} {γ δ : H.root}
    (h0 : (IsKilling.rootSystem H).root γ + (IsKilling.rootSystem H).root δ ≠ 0)
    (hS : ∀ k : H.root, (IsKilling.rootSystem H).root k =
      (IsKilling.rootSystem H).root γ + (IsKilling.rootSystem H).root δ → k ∈ S) :
    rootSpace H ((γ : H → K) + (δ : H → K)) ≤ rootSpaceSpan H S := by
  rcases eq_or_ne (rootSpace H ((γ : H → K) + (δ : H → K))) ⊥ with h | h
  · rw [h]; exact bot_le
  -- the sum is a nonzero weight, hence a root `k`
  have hne : (⟨(γ : H → K) + (δ : H → K), h⟩ : Weight K H L).IsNonZero := by
    intro hzero
    refine h0 (LinearMap.ext fun z ↦ ?_)
    simpa [Weight.toLinear_apply] using congrFun hzero z
  let k : H.root := ⟨⟨(γ : H → K) + (δ : H → K), h⟩, by simpa [LieSubalgebra.root] using hne⟩
  have hk : (IsKilling.rootSystem H).root k =
      (IsKilling.rootSystem H).root γ + (IsKilling.rootSystem H).root δ :=
    LinearMap.ext fun z ↦ by simp [k, Weight.toLinear_apply]
  exact rootSpace_le_rootSpaceSpan (α := k) (hS k hk)

/-- The root space of the sum of two members of a special closed set of roots lies in the span of
that set. -/
theorem rootSpace_add_le_rootSpaceSpan {S : Set H.root} (hS : IsSpecialClosedRootSet H S)
    {α β : H.root} (hα : α ∈ S) (hβ : β ∈ S) :
    rootSpace H ((α : H → K) + (β : H → K)) ≤ rootSpaceSpan H S :=
  -- the sum is nonzero, since `α = -β` would put an opposite pair inside `S`
  rootSpace_add_le_rootSpaceSpan_of_forall (fun h => hS.reflectionPerm_self_notMem β hβ <|
    (RootPairing.root_eq_neg_iff _).mp (eq_neg_of_add_eq_zero_left h) ▸ hα) (hS.add_mem α hα β hβ)

variable {Φ : LinearMap.BilinForm K L}

/-- If no root in `T` is the negative of a root in `S`, then an invariant form pairs the sums of the
root spaces of `S` and of `T` to zero. -/
theorem _root_.LinearMap.BilinForm.lieInvariant.apply_eq_zero_of_mem_rootSpaceSpan_of_neg_notMem
    (hΦ : Φ.lieInvariant L) {S T : Set H.root} {x y : L} (hx : x ∈ rootSpaceSpan H S)
    (hy : y ∈ rootSpaceSpan H T) (h : ∀ α ∈ S, -α ∉ T) : Φ x y = 0 := by
  refine (hΦ.lieSubalgebra H).apply_eq_zero_of_mem_genWeightSpaceSpan_of_add_ne_zero hx hy ?_
  rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ h0
  have hβα : β = -α := Subtype.ext <| by
    rw [IsKilling.val_neg_root]
    exact Weight.ext fun z ↦ eq_neg_of_add_eq_zero_right (congrFun h0 z)
  exact h α hα (hβα ▸ hβ)

variable (b : (IsKilling.rootSystem H).Base)

/-- Negating a negative root gives a positive root. -/
theorem neg_mem_posRoots_of_mem_negRoots {i : H.root}
    (hi : i ∈ negRoots (IsKilling.rootSystem H) b) :
    -i ∈ posRoots (IsKilling.rootSystem H) b := by
  rw [← IsKilling.rootSystem_reflectionPerm_self_eq_neg i]
  exact (reflectionPerm_self_mem_posRoots_iff_mem_negRoots
    (IsKilling.rootSystem H) b i).mpr hi

/-- Negating a positive root gives a negative root. -/
theorem neg_mem_negRoots_of_mem_posRoots {i : H.root}
    (hi : i ∈ posRoots (IsKilling.rootSystem H) b) :
    -i ∈ negRoots (IsKilling.rootSystem H) b := by
  rw [← IsKilling.rootSystem_reflectionPerm_self_eq_neg i]
  exact (reflectionPerm_self_mem_negRoots_iff_mem_posRoots
    (IsKilling.rootSystem H) b i).mpr hi

variable {b} in
/-- Positive root spaces are orthogonal for the Killing form, because the sum of two positive roots
is nonzero. -/
theorem killingForm_eq_zero_of_mem_posRoots {α β : H.root}
    (hα : α ∈ posRoots (IsKilling.rootSystem H) b)
    (hβ : β ∈ posRoots (IsKilling.rootSystem H) b) {x y : L}
    (hx : x ∈ rootSpace H (α : H → K)) (hy : y ∈ rootSpace H (β : H → K)) :
    killingForm K L x y = 0 :=
  (traceForm_lieInvariant K L L).apply_eq_zero_of_mem_rootSpaceSpan_of_neg_notMem
    (rootSpace_le_rootSpaceSpan hα hx) (rootSpace_le_rootSpaceSpan hβ hy) fun _ hα ↦
      Set.disjoint_right.1 (disjoint_posRoots_negRoots _ b) (neg_mem_negRoots_of_mem_posRoots b hα)

variable {b} in
/-- **A dominant element takes natural values on the positive roots**, not only on the simple ones,
since a positive root is a natural combination of the simple roots. -/
theorem exists_nat_root_apply_of_mem_posRoots {x : H}
    (hx : ∀ j ∈ b.support, ∃ n : ℕ, (j : Weight K H L) x = n) {i : H.root}
    (hi : i ∈ posRoots (IsKilling.rootSystem H) b) :
    ∃ n : ℕ, (i : Weight K H L) x = n := by
  classical
  obtain ⟨f, -, hsum⟩ := exists_root_eq_sum_nat_of_mem_posRoots (IsKilling.rootSystem H) b hi
  -- name the natural value at `x` of each simple root
  obtain ⟨g, hg⟩ : ∃ g : H.root → ℕ, ∀ j ∈ b.support, (j : Weight K H L) x = g j :=
    ⟨fun j ↦ if hj : j ∈ b.support then (hx j hj).choose else 0,
      fun j hj ↦ by simpa only [dite_eq_left hj] using (hx j hj).choose_spec⟩
  refine ⟨∑ j ∈ b.support, f j * g j, ?_⟩
  have hval := congr($hsum x)
  simp only [IsKilling.rootSystem_root_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    Weight.toLinear_apply] at hval
  rw [hval, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [hg j hj, nsmul_eq_mul, Nat.cast_mul]

variable {b} in
/-- **A dominant element takes nonpositive integer values on the negative roots**: the negative of
a negative root is a positive root. -/
theorem exists_nat_root_apply_eq_neg_of_mem_negRoots {x : H}
    (hx : ∀ j ∈ b.support, ∃ n : ℕ, (j : Weight K H L) x = n) {i : H.root}
    (hi : i ∈ negRoots (IsKilling.rootSystem H) b) :
    ∃ n : ℕ, (i : Weight K H L) x = -n := by
  obtain ⟨n, hn⟩ := exists_nat_root_apply_of_mem_posRoots hx
    ((reflectionPerm_self_mem_posRoots_iff_mem_negRoots (IsKilling.rootSystem H) b i).mpr hi)
  refine ⟨n, ?_⟩
  have hroot : (IsKilling.rootSystem H).root ((IsKilling.rootSystem H).reflectionPerm i i) =
      -(IsKilling.rootSystem H).root i := by
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
  have hval := congr($hroot x)
  simp only [IsKilling.rootSystem_root_apply, Weight.toLinear_apply, LinearMap.neg_apply] at hval
  rw [← hn, hval, neg_neg]

/-- A sum over all roots is the sum, over the positive roots, of the terms at each root and its
negative. -/
theorem sum_root_eq_sum_posRootsFinset {A : Type*} [AddCommMonoid A] (f : H.root → A) :
    ∑ a, f a = ∑ i ∈ posRootsFinset (IsKilling.rootSystem H) b, (f i + f (-i)) := by
  classical
  have hunion : posRootsFinset (IsKilling.rootSystem H) b ∪
      negRootsFinset (IsKilling.rootSystem H) b = Finset.univ := by
    ext i
    simp only [Finset.mem_union, mem_posRootsFinset, mem_negRootsFinset, mem_posRoots,
      mem_negRoots, Finset.mem_univ, iff_true]
    exact em _
  have hdisj : Disjoint (posRootsFinset (IsKilling.rootSystem H) b)
      (negRootsFinset (IsKilling.rootSystem H) b) :=
    Finset.disjoint_left.mpr fun i hi hi' ↦
      (mem_negRoots _ b i).mp ((mem_negRootsFinset _ b i).mp hi')
        ((mem_posRoots _ b i).mp ((mem_posRootsFinset _ b i).mp hi))
  have hswap : ∑ i ∈ negRootsFinset (IsKilling.rootSystem H) b, f i =
      ∑ i ∈ posRootsFinset (IsKilling.rootSystem H) b, f (-i) := by
    refine Finset.sum_equiv (Equiv.neg H.root) (fun i ↦ ?_) (fun i _ ↦ by simp)
    simp only [Equiv.neg_apply, mem_negRootsFinset, mem_posRootsFinset]
    exact ⟨fun hi ↦ neg_mem_posRoots_of_mem_negRoots b hi,
      fun hi ↦ by simpa using neg_mem_negRoots_of_mem_posRoots b hi⟩
  rw [← hunion, Finset.sum_union hdisj, hswap, Finset.sum_add_distrib]

/-- Regrouping a weighted sum over all weights, for an odd function `c` of the weight, as a sum
over the positive roots: the weights outside the roots contribute zero, and the terms at a root and
its negative agree. -/
theorem inv_four_smul_sum_weight_eq_inv_two_smul_sum_posRoots
    {A : Type*} [AddCommGroup A] [Module K A] (c : Weight K H L → A)
    (hcneg : ∀ chi : Weight K H L, c (-chi) = -c chi)
    (h : H) :
    (4 : K)⁻¹ • ∑ chi : Weight K H L, chi h • c chi =
      (2 : K)⁻¹ • ∑ a ∈ posRootsFinset (IsKilling.rootSystem H) b,
        ((a : Weight K H L) h • c (a : Weight K H L)) := by
  classical
  rw [← Finset.sum_sdiff (Finset.subset_univ H.root)]
  have hzero : ∑ chi ∈ Finset.univ \ H.root, chi h • c chi = 0 := by
    refine Finset.sum_eq_zero fun chi hchi ↦ ?_
    have hz : chi.IsZero := not_not.mp (by simpa [LieSubalgebra.root] using
      (Finset.mem_sdiff.mp hchi).2)
    rw [hz.eq]
    simp
  rw [hzero, zero_add, ← Finset.sum_coe_sort H.root,
    sum_root_eq_sum_posRootsFinset b]
  have hpair : ∀ a : H.root,
      ((a : Weight K H L) h • c a + ((-a : H.root) : Weight K H L) h •
        c ((-a : H.root) : Weight K H L)) =
        (2 : K) • ((a : Weight K H L) h • c a) := by
    intro a
    -- `val_neg_root` is the named interface exposing the definitional compatibility between
    -- root-subtype negation and weight negation; evaluation compatibility follows from it.
    have hneg_coe : ((-a : H.root) : Weight K H L) = -(a : Weight K H L) :=
      IsKilling.val_neg_root
    have hneg_apply : ((-a : H.root) : Weight K H L) h = -((a : Weight K H L) h) := by
      exact congrArg (fun chi : Weight K H L ↦ chi h) hneg_coe
    rw [hneg_apply, hneg_coe, hcneg]
    simp only [smul_neg]
    module
  have hsum :
      ∑ a ∈ posRootsFinset (IsKilling.rootSystem H) b,
          ((a : Weight K H L) h • c (a : Weight K H L) +
            ((-a : H.root) : Weight K H L) h •
              c ((-a : H.root) : Weight K H L)) =
        (2 : K) • ∑ a ∈ posRootsFinset (IsKilling.rootSystem H) b,
          ((a : Weight K H L) h • c (a : Weight K H L)) := by
    rw [Finset.sum_congr rfl fun a _ ↦ hpair a, ← Finset.smul_sum]
  calc
    _ = (4 : K)⁻¹ • ((2 : K) •
        ∑ a ∈ posRootsFinset (IsKilling.rootSystem H) b,
          ((a : Weight K H L) h • c (a : Weight K H L))) :=
      congrArg ((4 : K)⁻¹ • ·) hsum
    _ = _ := by
      rw [smul_smul]
      congr 1
      norm_num

/-- The positive roots are a special closed set of roots: heights add, and a positive root never
has a positive negative. -/
theorem isSpecialClosedRootSet_posRoots :
    IsSpecialClosedRootSet H (posRoots (IsKilling.rootSystem H) b) where
  add_mem _ hα _ hβ _ hk := add_mem_posRoots _ b hα hβ hk
  reflectionPerm_self_notMem _ hα := reflectionPerm_self_notMem_posRoots _ b hα

/-- The negative roots are a special closed set of roots. -/
theorem isSpecialClosedRootSet_negRoots :
    IsSpecialClosedRootSet H (negRoots (IsKilling.rootSystem H) b) where
  add_mem _ hα _ hβ _ hk := add_mem_negRoots _ b hα hβ hk
  reflectionPerm_self_notMem _ hα := reflectionPerm_self_notMem_negRoots _ b hα

variable (H) in
/-- The span of the root spaces indexed by a special closed set `S` of roots, as a Lie subalgebra
of `L`. -/
def rootSpaceSubalgebra (S : Set H.root) (hS : IsSpecialClosedRootSet H S) : LieSubalgebra K L where
  __ := (rootSpaceSpan H S : Submodule K L)
  lie_mem' hx hy :=
    lie_mem_rootSpaceSpan
      (by rintro _ ⟨α, hα, rfl⟩ β hβ; exact rootSpace_add_le_rootSpaceSpan hS hα hβ) hx hy

@[simp]
theorem mem_rootSpaceSubalgebra {S : Set H.root} (hS : IsSpecialClosedRootSet H S) (x : L) :
    x ∈ rootSpaceSubalgebra H S hS ↔ x ∈ rootSpaceSpan H S :=
  Iff.rfl

/-- The carrier of the Lie subalgebra spanned by a special closed set `S` of roots is the span of
the root spaces indexed by `S`; the bracket-closure the definition supplies costs the carrier
nothing. -/
theorem rootSpaceSubalgebra_toSubmodule {S : Set H.root} (hS : IsSpecialClosedRootSet H S) :
    (rootSpaceSubalgebra H S hS : Submodule K L) = (rootSpaceSpan H S : Submodule K L) :=
  SetLike.ext fun _ => Iff.rfl

/-- The Lie subalgebra spanned by a special closed set `S` of roots is contained in a Lie
subalgebra `K'` exactly when each of the root spaces indexed by `S` is. -/
theorem rootSpaceSubalgebra_le_iff {S : Set H.root} (hS : IsSpecialClosedRootSet H S)
    {K' : LieSubalgebra K L} :
    rootSpaceSubalgebra H S hS ≤ K' ↔ ∀ α ∈ S, ∀ x ∈ rootSpace H (α : H → K), x ∈ K' := by
  refine ⟨fun h α hα _ hx => h (rootSpace_le_rootSpaceSpan hα hx), fun h => ?_⟩
  rw [← LieSubalgebra.toSubmodule_le_toSubmodule, rootSpaceSubalgebra_toSubmodule,
    rootSpaceSpan_eq_iSup, LieSubmodule.iSup_toSubmodule]
  exact iSup_le fun α => h α α.property

/-! ### The nilradicals and the Borel subalgebra -/

variable (H)

/-- The **positive nilradical** `n⁺ = ⨁_{α > 0} Lα` of the positive system determined by `b`. -/
noncomputable def positiveNilradical : LieSubalgebra K L :=
  rootSpaceSubalgebra H _ (isSpecialClosedRootSet_posRoots b)

/-- The **negative nilradical** `n⁻ = ⨁_{α < 0} Lα` of the positive system determined by `b`. -/
noncomputable def negativeNilradical : LieSubalgebra K L :=
  rootSpaceSubalgebra H _ (isSpecialClosedRootSet_negRoots b)

@[simp]
theorem mem_positiveNilradical (x : L) :
    x ∈ positiveNilradical H b ↔ x ∈ rootSpaceSpan H (posRoots (IsKilling.rootSystem H) b) :=
  Iff.rfl

@[simp]
theorem mem_negativeNilradical (x : L) :
    x ∈ negativeNilradical H b ↔ x ∈ rootSpaceSpan H (negRoots (IsKilling.rootSystem H) b) :=
  Iff.rfl

/-- The positive nilradical of the opposite base, the image of `b` under the automorphism `-1` of
the root system, is the negative nilradical of `b`. -/
@[simp]
theorem positiveNilradical_map_neg :
    positiveNilradical H (b.map (RootPairing.Equiv.neg (IsKilling.rootSystem H))) =
      negativeNilradical H b := by
  ext x
  simp [← image_reflectionPerm_self_posRoots]

/-- The negative nilradical of the opposite base, the image of `b` under the automorphism `-1` of
the root system, is the positive nilradical of `b`. -/
@[simp]
theorem negativeNilradical_map_neg :
    negativeNilradical H (b.map (RootPairing.Equiv.neg (IsKilling.rootSystem H))) =
      positiveNilradical H b := by
  ext x
  simp [← image_reflectionPerm_self_negRoots]

/-- The positive nilradical contains the root space of every positive root. -/
theorem mem_positiveNilradical_of_mem_rootSpace {α : H.root}
    (hα : α ∈ posRoots (IsKilling.rootSystem H) b) {x : L}
    (hx : x ∈ rootSpace H (α : H → K)) : x ∈ positiveNilradical H b :=
  rootSpace_le_rootSpaceSpan (S := posRoots (IsKilling.rootSystem H) b) hα hx

/-- The negative nilradical contains the root space of every negative root. -/
theorem mem_negativeNilradical_of_mem_rootSpace {α : H.root}
    (hα : α ∈ negRoots (IsKilling.rootSystem H) b) {x : L}
    (hx : x ∈ rootSpace H (α : H → K)) : x ∈ negativeNilradical H b :=
  rootSpace_le_rootSpaceSpan (S := negRoots (IsKilling.rootSystem H) b) hα hx

/-- The positive nilradical is contained in a Lie subalgebra `K'` exactly when the root space of
every positive root is. -/
theorem positiveNilradical_le_iff {K' : LieSubalgebra K L} :
    positiveNilradical H b ≤ K' ↔
      ∀ α ∈ posRoots (IsKilling.rootSystem H) b, ∀ x ∈ rootSpace H (α : H → K), x ∈ K' :=
  rootSpaceSubalgebra_le_iff (isSpecialClosedRootSet_posRoots b)

/-- The negative nilradical is contained in a Lie subalgebra `K'` exactly when the root space of
every negative root is. -/
theorem negativeNilradical_le_iff {K' : LieSubalgebra K L} :
    negativeNilradical H b ≤ K' ↔
      ∀ α ∈ negRoots (IsKilling.rootSystem H) b, ∀ x ∈ rootSpace H (α : H → K), x ∈ K' :=
  rootSpaceSubalgebra_le_iff (isSpecialClosedRootSet_negRoots b)

variable {H b} in
/-- **Induction from the simple root spaces.** A property of elements of `L` that is closed under
brackets and holds on the root space of every simple root holds on the root space of every positive
root. -/
theorem rootSpace_induction_of_mem_posRoots {p : L → Prop} (hlie : ∀ x y, p x → p y → p ⁅x, y⁆)
    (hp : ∀ i ∈ b.support, ∀ x ∈ rootSpace H ((i : Weight K H L) : H → K), p x) {k : H.root}
    (hk : k ∈ posRoots (IsKilling.rootSystem H) b) :
    ∀ x ∈ rootSpace H ((k : Weight K H L) : H → K), p x := by
  refine RootPairing.Base.IsPos.induction_on_add (p := fun k : H.root ↦
    ∀ x ∈ rootSpace H ((k : Weight K H L) : H → K), p x)
    ((mem_posRoots _ b k).mp hk) hp fun i j k hijk hi hj x hx ↦ ?_
  have hfun : ⇑(k : Weight K H L) = ⇑(i : Weight K H L) + ⇑(j : Weight K H L) := by
    ext h
    simpa using LinearMap.congr_fun hijk h
  -- `x` is the bracket of a fixed root vector of `αᵢ` with a root vector of the simple root `αⱼ`
  obtain ⟨a, ha, ha0⟩ := (i : Weight K H L).exists_ne_zero
  rw [hfun] at hx
  obtain ⟨c, hc, rfl⟩ := exists_mem_rootSpace_lie_eq (H.isNonZero_coe_root i)
    (H.isNonZero_coe_root j) (by rw [← hfun]; exact H.isNonZero_coe_root k)
    (by rw [← hfun]; exact (k : Weight K H L).genWeightSpace_ne_bot) ha ha0 hx
  exact hlie a c (hi a ha) (hp j hj c hc)

variable {H} in
/-- **Simple root vectors generate the positive nilradical.** The positive nilradical of a base is
the Lie subalgebra generated by nonzero vectors in the root spaces of the simple roots. -/
theorem _root_.RootPairing.Base.positiveNilradical_eq_lieSpan_of_mem_rootSpace
    {e : b.support → L} (he : ∀ i : b.support, e i ∈ rootSpace H ((i : H.root) : Weight K H L))
    (he0 : ∀ i, e i ≠ 0) : positiveNilradical H b = LieSubalgebra.lieSpan K L (Set.range e) := by
  refine le_antisymm ((positiveNilradical_le_iff H b).2 fun α hα ↦ ?_) ?_
  · refine rootSpace_induction_of_mem_posRoots (fun _ _ ↦ LieSubalgebra.lie_mem _)
      (fun i hi x hx ↦ ?_) hα
    have hspan := IsKilling.toSubmodule_rootSpace_eq_span (i : Weight K H L)
      (H.isNonZero_coe_root i) (e ⟨i, hi⟩) (he0 ⟨i, hi⟩) (he ⟨i, hi⟩)
    rw [← LieSubmodule.mem_toSubmodule, hspan, Submodule.mem_span_singleton] at hx
    obtain ⟨c, rfl⟩ := hx
    exact SMulMemClass.smul_mem c (LieSubalgebra.subset_lieSpan ⟨(⟨i, hi⟩ : b.support), rfl⟩)
  · rw [LieSubalgebra.lieSpan_le, Set.range_subset_iff]
    exact fun i ↦ mem_positiveNilradical_of_mem_rootSpace H b
      (support_subset_posRoots (IsKilling.rootSystem H) b i.property) (he i)

/-- The automorphism `-1` of the root system carries a root to its negative, as a weight. -/
private theorem coe_neg_indexEquiv_apply (i : H.root) :
    ⇑((RootPairing.Equiv.neg (IsKilling.rootSystem H)).indexEquiv i : Weight K H L) =
      -⇑(i : Weight K H L) := by
  ext x
  simpa only [RootPairing.Equiv.neg_indexEquiv_apply, IsKilling.rootSystem_root_apply,
    Weight.toLinear_apply, LinearMap.neg_apply, Pi.neg_apply] using
      LinearMap.congr_fun ((IsKilling.rootSystem H).root_reflectionPerm_self i) x

variable {H b} in
/-- **Induction from the root spaces of the negatives of the simple roots.** A property of elements
of `L` that is closed under brackets and holds on the root space of `-α` for every simple root `α`
holds on the root space of every negative root. -/
theorem rootSpace_induction_of_mem_negRoots {p : L → Prop} (hlie : ∀ x y, p x → p y → p ⁅x, y⁆)
    (hp : ∀ i ∈ b.support, ∀ x ∈ rootSpace H (-((i : Weight K H L) : H → K)), p x) {k : H.root}
    (hk : k ∈ negRoots (IsKilling.rootSystem H) b) :
    ∀ x ∈ rootSpace H ((k : Weight K H L) : H → K), p x := by
  classical
  -- These are the positive roots of the opposite base.
  let e := RootPairing.Equiv.neg (IsKilling.rootSystem H)
  refine rootSpace_induction_of_mem_posRoots (b := b.map e) hlie (fun i hi ↦ ?_) ?_
  · obtain ⟨j, rfl⟩ := e.indexEquiv.surjective i
    rw [RootPairing.Base.support_map_eq, e.indexEquiv.injective.mem_finset_image] at hi
    rw [coe_neg_indexEquiv_apply]
    exact hp j hi
  · rwa [posRoots_map, Set.image_congr fun i _ ↦ RootPairing.Equiv.neg_indexEquiv_apply _ i,
      image_reflectionPerm_self_posRoots]

variable {H} in
/-- **Negative simple root vectors generate the negative nilradical.** The negative nilradical of a
base is the Lie subalgebra generated by nonzero vectors in the root spaces of the negatives of the
simple roots. -/
theorem _root_.RootPairing.Base.negativeNilradical_eq_lieSpan_of_mem_rootSpace
    {f : b.support → L}
    (hf : ∀ i : b.support, f i ∈ rootSpace H (-(((i : H.root) : Weight K H L) : H → K)))
    (hf0 : ∀ i, f i ≠ 0) : negativeNilradical H b = LieSubalgebra.lieSpan K L (Set.range f) := by
  classical
  let e := RootPairing.Equiv.neg (IsKilling.rootSystem H)
  let σ : b.support ≃ (b.map e).support := e.indexEquiv.subtypeEquiv fun i ↦ by
    rw [RootPairing.Base.support_map_eq, e.indexEquiv.injective.mem_finset_image]
  rw [← positiveNilradical_map_neg, ← σ.symm.surjective.range_comp f]
  refine (b.map e).positiveNilradical_eq_lieSpan_of_mem_rootSpace (fun i ↦ ?_) fun i ↦ hf0 _
  obtain ⟨i, rfl⟩ := σ.surjective i
  rw [Function.comp_apply, σ.symm_apply_apply, Equiv.subtypeEquiv_apply, coe_neg_indexEquiv_apply]
  exact hf i

variable {H b} in
/-- **The positive eigenspaces of a dominant element lie in the positive nilradical.** If every
simple root takes a natural value at `x : H`, then a generalized eigenvector of `ad x` whose
eigenvalue is a nonzero natural number lies in `n⁺`. Such a vector is a sum of root vectors for
roots taking that value at `x`, and a root taking a positive value at a dominant element is
positive. -/
theorem mem_positiveNilradical_of_mem_genWeightSpaceOf {x : H}
    (hx : ∀ j ∈ b.support, ∃ n : ℕ, (j : Weight K H L) x = n) {n : ℕ} (hn : n ≠ 0) {y : L}
    (hy : y ∈ genWeightSpaceOf L (n : K) x) : y ∈ positiveNilradical H b := by
  rw [genWeightSpaceOf_eq_iSup_genWeightSpace] at hy
  refine (mem_positiveNilradical H b y).mpr ?_
  suffices hle : ⨆ (χ : Weight K H L) (_ : χ x = n), genWeightSpace L χ ≤
      rootSpaceSpan H (posRoots (IsKilling.rootSystem H) b) from hle hy
  refine iSup₂_le fun χ hχ ↦ ?_
  have hχ0 : χ.IsNonZero := fun hz ↦ hn <| by
    have := congr_fun hz x
    simp only [hχ, Pi.zero_apply] at this
    exact_mod_cast this
  let jχ : H.root := ⟨χ, by simpa [LieSubalgebra.root] using hχ0⟩
  -- `χ` is positive: on a negative root `x` takes a nonpositive value, not `n`
  have hposχ : jχ ∈ posRoots (IsKilling.rootSystem H) b := by
    refine (mem_posRoots_or_mem_negRoots (IsKilling.rootSystem H) b jχ).resolve_right
      fun hneg ↦ hn ?_
    -- the root `jχ` coerces back to the weight `χ`
    obtain ⟨m, hm : χ x = -m⟩ := exists_nat_root_apply_eq_neg_of_mem_negRoots hx hneg
    have hcast : ((n + m : ℕ) : K) = 0 := by
      rw [Nat.cast_add, ← hχ, hm, neg_add_cancel]
    have := Nat.cast_eq_zero.mp hcast
    omega
  exact rootSpace_le_rootSpaceSpan (α := jχ) hposχ

/-- The **Borel subalgebra** `𝔟 = H + n⁺` of the positive system determined by `b`.

It is a subalgebra because `H` is one, because `⁅H, n⁺⁆ ≤ n⁺` — the root spaces being
`H`-submodules — and because `n⁺` is one. -/
noncomputable def borelSubalgebra : LieSubalgebra K L :=
  LieSubalgebra.supOfLieMem H.toSubmodule (positiveNilradical H b)
    (fun _ hx _ hy ↦ LieSubalgebra.lie_eq_zero_of_mem hx hy)
    (fun x hx _ hy ↦ LieSubmodule.lie_mem _ (x := (⟨x, hx⟩ : H)) hy)

/-- The carrier of the Borel subalgebra is the submodule sum `H + n⁺`; no closure is needed. This
is the concrete description the construction supplies, `TauCeti.mem_borelSubalgebra` being the
canonical membership criterion. -/
theorem borelSubalgebra_toSubmodule :
    (borelSubalgebra H b : Submodule K L)
      = (H : Submodule K L) ⊔ (positiveNilradical H b : Submodule K L) :=
  LieSubalgebra.toSubmodule_supOfLieMem _ _

/-- The Cartan subalgebra is contained in the Borel subalgebra. -/
theorem le_borelSubalgebra : H ≤ borelSubalgebra H b :=
  LieSubalgebra.le_supOfLieMem_left _ _

/-- The positive nilradical is contained in the Borel subalgebra. -/
theorem positiveNilradical_le_borelSubalgebra :
    positiveNilradical H b ≤ borelSubalgebra H b :=
  LieSubalgebra.le_supOfLieMem_right _ _

/-- The Borel subalgebra is the join `H ⊔ n⁺` of the Cartan subalgebra and the positive nilradical
in the lattice of Lie subalgebras: no closure is needed, the submodule sum `H + n⁺` being already
a Lie subalgebra. -/
theorem borelSubalgebra_eq_sup : borelSubalgebra H b = H ⊔ positiveNilradical H b :=
  LieSubalgebra.supOfLieMem_eq_sup _ _

@[simp]
theorem mem_borelSubalgebra (x : L) :
    x ∈ borelSubalgebra H b ↔ x ∈ H ⊔ positiveNilradical H b := by
  rw [borelSubalgebra_eq_sup]

/-- The positive nilradical is a Lie ideal of the Borel subalgebra: `⁅𝔟, n⁺⁆ ≤ n⁺`. -/
theorem lie_mem_positiveNilradical_of_mem_borelSubalgebra {x y : L}
    (hx : x ∈ borelSubalgebra H b) (hy : y ∈ positiveNilradical H b) :
    ⁅x, y⁆ ∈ positiveNilradical H b := by
  rw [← LieSubalgebra.mem_toSubmodule, borelSubalgebra_toSubmodule, Submodule.mem_sup] at hx
  obtain ⟨u, hu, m, hm, rfl⟩ := hx
  rw [add_lie]
  exact add_mem (LieSubmodule.lie_mem _ (x := (⟨u, hu⟩ : H)) hy)
    ((positiveNilradical H b).lie_mem hm hy)

/-- The bracket of two elements of the Borel subalgebra lies in the positive nilradical:
`⁅𝔟, 𝔟⁆ ≤ n⁺`, the Cartan subalgebra being abelian. -/
theorem lie_mem_positiveNilradical_of_mem_borelSubalgebra_of_mem_borelSubalgebra
    {x y : L} (hx : x ∈ borelSubalgebra H b) (hy : y ∈ borelSubalgebra H b) :
    ⁅x, y⁆ ∈ positiveNilradical H b :=
  LieSubalgebra.lie_mem_of_mem_supOfLieMem _ _ hx hy

/-! ### The triangular decomposition -/

/-- Every root space lies in `n⁻ + 𝔟`: a positive root contributes to the Borel subalgebra and a
negative one to the negative nilradical. -/
private theorem rootSpace_le_negativeNilradical_sup_borelSubalgebra (α : H.root) :
    (rootSpace H (α : H → K) : Submodule K L) ≤
      (negativeNilradical H b : Submodule K L) ⊔ (borelSubalgebra H b : Submodule K L) := by
  intro x hx
  by_cases hα : α ∈ posRoots (IsKilling.rootSystem H) b
  · exact Submodule.mem_sup_right (positiveNilradical_le_borelSubalgebra H b
      (mem_positiveNilradical_of_mem_rootSpace H b hα hx))
  · exact Submodule.mem_sup_left (mem_negativeNilradical_of_mem_rootSpace H b
      ((not_mem_posRoots_iff_mem_negRoots _ b α).mp hα) hx)

/-- **The triangular decomposition** `L = n⁻ + (H + n⁺)`: the negative nilradical and the Borel
subalgebra together span `L`. This is the spanning half of `L = n⁻ ⊕ H ⊕ n⁺`, and it is exactly
what the root space decomposition of `L` supplies. -/
@[simp]
theorem negativeNilradical_sup_borelSubalgebra_eq_top :
    (negativeNilradical H b : Submodule K L) ⊔ (borelSubalgebra H b : Submodule K L) = ⊤ := by
  refine top_le_iff.mp ?_
  have htop : ((⊤ : LieSubmodule K H L) : Submodule K L) ≤
      (negativeNilradical H b : Submodule K L) ⊔ (borelSubalgebra H b : Submodule K L) := by
    rw [← LieModule.iSup_genWeightSpace_eq_top' K H L, LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun χ => ?_
    by_cases hχ : χ.IsNonZero
    · exact rootSpace_le_negativeNilradical_sup_borelSubalgebra H b
        ⟨χ, by simpa [LieSubalgebra.root] using hχ⟩
    · rw [not_not] at hχ
      refine le_trans (le_of_eq ?_) (le_sup_of_le_right (le_borelSubalgebra H b))
      rw [hχ.eq]
      exact (congrArg LieSubmodule.toSubmodule (LieAlgebra.rootSpace_zero_eq K L H)).trans
        H.coe_toLieSubmodule
  simpa using htop

/-- **The triangular decomposition, as a splitting of an element of `L`**: every `x : L` is the sum
of an element of the negative nilradical and an element of the Borel subalgebra. -/
theorem exists_mem_negativeNilradical_add_mem_borelSubalgebra (x : L) :
    ∃ g ∈ negativeNilradical H b, ∃ y ∈ borelSubalgebra H b, g + y = x := by
  refine Submodule.mem_sup.mp ?_
  rw [negativeNilradical_sup_borelSubalgebra_eq_top]
  trivial

/-- **The negative nilradical meets the Borel subalgebra trivially**: `n⁻` is spanned by the root
spaces of the negative roots and `𝔟` by the root space of the zero weight together with those of
the positive roots, and the weight spaces of `L` are independent. -/
theorem disjoint_negativeNilradical_borelSubalgebra :
    Disjoint (negativeNilradical H b : Submodule K L) (borelSubalgebra H b : Submodule K L) := by
  set S := (fun α : H.root ↦ (α : H → K)) '' negRoots (IsKilling.rootSystem H) b
  set T := insert (0 : H → K)
    ((fun α : H.root ↦ (α : H → K)) '' posRoots (IsKilling.rootSystem H) b)
  have hST : Disjoint S T := by
    rw [Set.disjoint_left]
    rintro _ ⟨α, hα, rfl⟩ (h0 | ⟨β, hβ, hβα⟩)
    · exact (Finset.mem_filter.mp α.property).2 h0
    · obtain rfl : β = α := Subtype.ext (DFunLike.coe_injective hβα)
      exact (not_mem_posRoots_iff_mem_negRoots _ b β).mpr hα hβ
  have hS : rootSpaceSpan H (negRoots (IsKilling.rootSystem H) b) ≤
      ⨆ χ ∈ S, genWeightSpace L χ :=
    genWeightSpaceSpan_le_iff.mpr fun χ hχ ↦ le_biSup (fun χ ↦ genWeightSpace L χ) hχ
  have hT : rootSpace H 0 ⊔ rootSpaceSpan H (posRoots (IsKilling.rootSystem H) b) ≤
      ⨆ χ ∈ T, genWeightSpace L χ :=
    sup_le (le_biSup (fun χ ↦ genWeightSpace L χ) (Set.mem_insert _ _))
      (genWeightSpaceSpan_le_iff.mpr fun χ hχ ↦
        le_biSup (fun χ ↦ genWeightSpace L χ) (Set.mem_insert_of_mem _ hχ))
  have hdisj := ((iSupIndep_genWeightSpace K H L).disjoint_biSup_biSup hST).mono hS hT
  rw [← LieSubmodule.disjoint_toSubmodule, LieSubmodule.sup_toSubmodule, rootSpace_zero_eq K L H,
    H.coe_toLieSubmodule] at hdisj
  rw [borelSubalgebra_toSubmodule]
  exact hdisj

/-- **The triangular decomposition, as a direct sum** `L = n⁻ ⊕ 𝔟`: the negative nilradical and the
Borel subalgebra are complementary submodules of `L`. -/
theorem isCompl_negativeNilradical_borelSubalgebra :
    IsCompl (negativeNilradical H b : Submodule K L) (borelSubalgebra H b : Submodule K L) :=
  ⟨disjoint_negativeNilradical_borelSubalgebra H b,
    codisjoint_iff.mpr (negativeNilradical_sup_borelSubalgebra_eq_top H b)⟩

end TriangularDecomposition

/-! ### A basis of root vectors of the negative nilradical -/

section NegativeNilradicalBasis

section RootVector

variable {K : Type u} {L : Type v} [Field K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

/-- A nonzero vector of the root space `L_{-α}`, for a root `α`. -/
private theorem exists_ne_zero_mem_rootSpace_neg (i : H.root) :
    ∃ x ∈ rootSpace H (-((i : Weight K H L) : H → K)), x ≠ 0 :=
  Weight.exists_ne_zero (R := K) (L := H) (M := L) (-i).val

/-- The chosen root vector of weight `-α`, for a root `α`. -/
private noncomputable def negRootVector (i : H.root) : L :=
  (exists_ne_zero_mem_rootSpace_neg i).choose

private theorem negRootVector_mem_rootSpace (i : H.root) :
    negRootVector i ∈ rootSpace H (-((i : Weight K H L) : H → K)) :=
  (exists_ne_zero_mem_rootSpace_neg i).choose_spec.1

private theorem negRootVector_ne_zero (i : H.root) : negRootVector i ≠ 0 :=
  (exists_ne_zero_mem_rootSpace_neg i).choose_spec.2

end RootVector

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (IsKilling.rootSystem H).Base)

/-- The root vector of weight `-α`, for a positive root `α`, as an element of the negative
nilradical. -/
private noncomputable def negRootVectorNilradical (i : posRoots (IsKilling.rootSystem H) b) :
    negativeNilradical H b :=
  ⟨negRootVector (i : H.root), mem_negativeNilradical_of_mem_rootSpace H b
    (neg_mem_negRoots_of_mem_posRoots b i.property) (negRootVector_mem_rootSpace (i : H.root))⟩

/-- The root vectors of weights `-α`, for `α` ranging over the positive roots, are linearly
independent: they are nonzero vectors of independent root spaces. -/
private theorem linearIndependent_negRootVectorNilradical :
    LinearIndependent K (negRootVectorNilradical b) := by
  refine LinearIndependent.of_comp (negativeNilradical H b).toSubmodule.subtype ?_
  have hind : iSupIndep fun i : posRoots (IsKilling.rootSystem H) b ↦
      (rootSpace H (-(((i : H.root) : Weight K H L) : H → K)) : Submodule K L) := by
    refine (LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace K H L)).comp
      (f := fun i : posRoots (IsKilling.rootSystem H) b ↦
        -(((i : H.root) : Weight K H L) : H → K)) fun i j hij ↦ ?_
    have : ((i : H.root) : Weight K H L) = ((j : H.root) : Weight K H L) :=
      Weight.ext fun h ↦ by simpa using congrFun hij h
    exact Subtype.ext (Subtype.ext this)
  exact hind.linearIndependent _ (fun i ↦ negRootVector_mem_rootSpace (i : H.root))
    fun i ↦ negRootVector_ne_zero (i : H.root)

/-- The root space of a negative root is the line through the chosen root vector. -/
private theorem rootSpace_le_span_negRootVector (i : H.root) :
    (rootSpace H (-((i : Weight K H L) : H → K)) : Submodule K L) ≤
      Submodule.span K {negRootVector i} := by
  intro x hx
  have hone : finrank K (rootSpace H (-((i : Weight K H L) : H → K))) = 1 :=
    IsKilling.finrank_rootSpace_eq_one (-(i : Weight K H L))
      (Weight.IsNonZero.neg (Finset.mem_filter.mp i.property).2)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero'
    (⟨negRootVector i, negRootVector_mem_rootSpace i⟩ :
      rootSpace H (-((i : Weight K H L) : H → K)))
    (by simpa using negRootVector_ne_zero i)).mp hone ⟨x, hx⟩
  rw [Submodule.mem_span_singleton]
  exact ⟨c, by simpa using congrArg Subtype.val hc⟩

/-- The root vectors of weights `-α`, for `α` ranging over the positive roots, span the negative
nilradical: it is the sum of the root spaces of the negative roots, and each is a line. -/
private theorem span_range_negRootVectorNilradical :
    ⊤ ≤ Submodule.span K (Set.range (negRootVectorNilradical b)) := by
  rintro ⟨x, hx⟩ -
  have hx' := hx
  rw [mem_negativeNilradical, rootSpaceSpan_eq_iSup, ← LieSubmodule.mem_toSubmodule,
    LieSubmodule.iSup_toSubmodule] at hx'
  have hle : (⨆ α : negRoots (IsKilling.rootSystem H) b,
      (rootSpace H ((α : H.root) : H → K)).toSubmodule) ≤
      (Submodule.span K (Set.range (negRootVectorNilradical b))).map
        (negativeNilradical H b).toSubmodule.subtype := by
    rw [Submodule.map_span, ← Set.range_comp]
    refine iSup_le fun α ↦ ?_
    have hα := neg_mem_posRoots_of_mem_negRoots b α.property
    refine (le_of_eq ?_).trans ((rootSpace_le_span_negRootVector (-(α : H.root))).trans
      (Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨⟨_, hα⟩, rfl⟩)))
    simp
  obtain ⟨y, hy, hyx⟩ := hle hx'
  obtain rfl : y = ⟨x, hx⟩ := Subtype.ext hyx
  exact hy

variable (H) in
/-- **A basis of the negative nilradical made of root vectors**: it is indexed by the positive
roots, and the vector of index `α` lies in the root space `L_{-α}`
(`TauCeti.negativeNilradicalBasis_mem_rootSpace`). Root spaces are lines, so this property
determines the basis up to rescaling each of its vectors. -/
noncomputable def negativeNilradicalBasis :
    Basis (posRoots (IsKilling.rootSystem H) b) K (negativeNilradical H b) :=
  Basis.mk (linearIndependent_negRootVectorNilradical b) (span_range_negRootVectorNilradical b)

/-- The basis vector of index `α` lies in the root space `L_{-α}`. -/
theorem negativeNilradicalBasis_mem_rootSpace (i : posRoots (IsKilling.rootSystem H) b) :
    (negativeNilradicalBasis H b i : L) ∈
      rootSpace H (-(((i : H.root) : Weight K H L) : H → K)) := by
  rw [negativeNilradicalBasis, Basis.mk_apply]
  exact negRootVector_mem_rootSpace (i : H.root)

/-- The Cartan subalgebra acts on the basis vector of index `α` through `-α`. -/
theorem lie_negativeNilradicalBasis (i : posRoots (IsKilling.rootSystem H) b) (h : H) :
    ⁅(h : L), (negativeNilradicalBasis H b i : L)⁆ =
      -(IsKilling.rootSystem H).root i h • (negativeNilradicalBasis H b i : L) := by
  rw [← LieSubalgebra.coe_bracket_of_module,
    IsKilling.lie_eq_smul_of_mem_rootSpace (negativeNilradicalBasis_mem_rootSpace b i) h]
  simp

variable (H) in
/-- The classes of the root vectors of the negative nilradical form a basis of the `𝔟`-module
`L/𝔟`, indexed by the positive roots: `n⁻` is a complement of `𝔟`
(`TauCeti.isCompl_negativeNilradical_borelSubalgebra`). -/
noncomputable def borelQuotientBasis :
    Basis (posRoots (IsKilling.rootSystem H) b) K
      (L ⧸ LieSubalgebra.toLieSubmodule (borelSubalgebra H b)) :=
  (negativeNilradicalBasis H b).map
    ((borelSubalgebra H b).toLieSubmodule.quotientEquivOfIsCompl
      (negativeNilradical H b : Submodule K L)
      (isCompl_negativeNilradical_borelSubalgebra H b).symm).symm

/-- The basis vector of `L/𝔟` of index `α` is the class of the root vector of weight `-α`. -/
@[simp]
theorem borelQuotientBasis_apply (i : posRoots (IsKilling.rootSystem H) b) :
    borelQuotientBasis H b i = LieSubmodule.Quotient.mk (negativeNilradicalBasis H b i : L) := by
  rw [borelQuotientBasis, Basis.map_apply]
  exact LieSubmodule.quotientEquivOfIsCompl_symm_apply _ (negativeNilradical H b : Submodule K L)
    _ (negativeNilradicalBasis H b i)

variable {b} in
/-- An element `h` of the Cartan subalgebra, seen in `𝔟`, acts on the basis vector of `L/𝔟` of
index `α` by `-α h`. -/
theorem lie_borelQuotientBasis (y : borelSubalgebra H b) (hy : (y : L) ∈ H)
    (i : posRoots (IsKilling.rootSystem H) b) :
    ⁅y, borelQuotientBasis H b i⁆ =
      -(IsKilling.rootSystem H).root i ⟨y, hy⟩ • borelQuotientBasis H b i := by
  have h : ⁅(y : L), (negativeNilradicalBasis H b i : L)⁆ = _ :=
    lie_negativeNilradicalBasis b i ⟨y, hy⟩
  rw [borelQuotientBasis_apply, ← LieSubmodule.Quotient.mk'_apply, ← LieModuleHom.map_lie,
    LieSubmodule.Quotient.mk'_apply, LieSubalgebra.coe_bracket_of_module, h,
    ← LieSubmodule.Quotient.mk'_apply, map_smul]

end NegativeNilradicalBasis

/-! ### The characters of the Borel subalgebra -/

section BorelCharacter

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (IsKilling.rootSystem H).Base)

/-- **The Cartan subalgebra meets the positive nilradical trivially**: `H` is the root space of
the zero weight, and the root spaces are independent. -/
theorem disjoint_cartan_positiveNilradical :
    Disjoint (H : Submodule K L) (positiveNilradical H b : Submodule K L) := by
  have h0 : (0 : H → K) ∉
      (fun α : H.root ↦ (α : H → K)) '' posRoots (IsKilling.rootSystem H) b := by
    rintro ⟨α, -, hα⟩
    exact (Finset.mem_filter.mp α.property).2 hα
  have hdisj :
      Disjoint (rootSpace H 0) (rootSpaceSpan H (posRoots (IsKilling.rootSystem H) b)) := by
    refine ((iSupIndep_genWeightSpace K H L).disjoint_biSup h0).mono_right ?_
    rw [rootSpaceSpan_eq_iSup]
    exact iSup_le fun α ↦ le_biSup (fun χ : H → K ↦ genWeightSpace L χ) ⟨α, α.property, rfl⟩
  rw [← LieSubmodule.disjoint_toSubmodule, rootSpace_zero_eq K L H, H.coe_toLieSubmodule] at hdisj
  exact hdisj.mono_right fun x hx ↦ (mem_positiveNilradical H b x).mp hx

attribute [local instance 100] LieRing.ofAssociativeRing

variable (lam : Dual K H)

/-- The partial linear map on `L` with domain `H + n⁺`, equal to `lam` on `H` and to `0` on
`n⁺`. -/
private noncomputable def borelPMap : L →ₗ.[K] K :=
  LinearPMap.sup ⟨(H : Submodule K L), lam⟩ ⟨(positiveNilradical H b : Submodule K L), 0⟩
    (LinearPMap.sup_h_of_disjoint _ _ (disjoint_cartan_positiveNilradical H b))

private theorem borelPMap_apply (x : (borelPMap H b lam).domain) (h : H)
    (n : positiveNilradical H b) (hx : (h : L) + n = x) :
    borelPMap H b lam x = lam h :=
  (LinearPMap.sup_apply _ (f := ⟨(H : Submodule K L), lam⟩)
    (g := ⟨(positiveNilradical H b : Submodule K L), 0⟩) h n x hx).trans (by simp)

/-- The **character of the Borel subalgebra of weight `lam`**: the linear form `h + n ↦ lam h` on
`𝔟 = H + n⁺`. It is a Lie algebra homomorphism to `K` because `⁅𝔟, 𝔟⁆ ≤ n⁺`, and it is the
character of the one-dimensional `𝔟`-module `K_lam` from which the Verma module of weight `lam`
is induced. -/
noncomputable def borelCharacter : LieCharacter K (borelSubalgebra H b) where
  toLinearMap := (borelPMap H b lam).toFun ∘ₗ
    (LinearEquiv.ofEq _ _ (borelSubalgebra_toSubmodule H b)).toLinearMap
  map_lie' {x y} := by
    rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self]
    exact borelPMap_apply H b lam _ 0 ⟨⁅x, y⁆,
      lie_mem_positiveNilradical_of_mem_borelSubalgebra_of_mem_borelSubalgebra H b x.property
          y.property⟩
      (zero_add _) |>.trans (map_zero lam)

private theorem borelCharacter_eq_borelPMap (x : borelSubalgebra H b) :
    borelCharacter H b lam x =
      borelPMap H b lam ⟨x, (LieSubalgebra.mem_supOfLieMem _ _).1 x.property⟩ :=
  (rfl)

/-- The character of weight `lam` restricts to `lam` on the Cartan subalgebra. -/
@[simp]
theorem borelCharacter_apply_of_mem_cartan {x : borelSubalgebra H b} (hx : (x : L) ∈ H) :
    borelCharacter H b lam x = lam ⟨x, hx⟩ := by
  rw [borelCharacter_eq_borelPMap]
  exact borelPMap_apply H b lam _ ⟨x, hx⟩ 0 (add_zero _)

/-- The character of weight `lam` vanishes on the positive nilradical. -/
@[simp]
theorem borelCharacter_apply_of_mem_positiveNilradical {x : borelSubalgebra H b}
    (hx : (x : L) ∈ positiveNilradical H b) : borelCharacter H b lam x = 0 := by
  rw [borelCharacter_eq_borelPMap]
  exact (borelPMap_apply H b lam _ 0 ⟨x, hx⟩ (zero_add _)).trans (map_zero lam)

end BorelCharacter

end TauCeti

/-! ### The orthogonal complement of the positive nilradical -/

namespace LinearMap.BilinForm.lieInvariant

open LieAlgebra TauCeti

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] {Φ : LinearMap.BilinForm K L}
  (b : (IsKilling.rootSystem H).Base)

/-- An invariant form pairs the positive nilradical and the Borel subalgebra to zero. -/
theorem apply_eq_zero_of_mem_positiveNilradical_of_mem_borelSubalgebra (hΦ : Φ.lieInvariant L)
    {x y : L} (hx : x ∈ positiveNilradical H b) (hy : y ∈ borelSubalgebra H b) : Φ x y = 0 := by
  rw [← LieSubalgebra.mem_toSubmodule, borelSubalgebra_toSubmodule, Submodule.mem_sup] at hy
  obtain ⟨u, hu, n, hn, rfl⟩ := hy
  rw [LieSubalgebra.mem_toSubmodule, mem_positiveNilradical] at hn
  rw [mem_positiveNilradical] at hx
  rw [map_add, hΦ.apply_eq_zero_of_mem_rootSpaceSpan_of_mem_cartan hx hu,
    hΦ.apply_eq_zero_of_mem_rootSpaceSpan_of_neg_notMem hx hn fun _ hα ↦ Set.disjoint_right.1
      (disjoint_posRoots_negRoots _ b) (neg_mem_negRoots_of_mem_posRoots b hα), add_zero]

/-- **The orthogonal complement of the positive nilradical is the Borel subalgebra**, for every
nondegenerate invariant form. -/
theorem orthogonal_positiveNilradical_eq_borelSubalgebra (hΦ : Φ.lieInvariant L)
    (hnd : Φ.SeparatingRight) :
    Φ.orthogonal (positiveNilradical H b).toSubmodule = (borelSubalgebra H b).toSubmodule := by
  refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦ LinearMap.BilinForm.mem_orthogonal_iff.2 fun y hy ↦
    hΦ.apply_eq_zero_of_mem_positiveNilradical_of_mem_borelSubalgebra b hy hx
  -- The component `g` of `x` in the negative nilradical is orthogonal to the whole of `L`.
  obtain ⟨g, hg, y, hy, rfl⟩ := exists_mem_negativeNilradical_add_mem_borelSubalgebra H b x
  suffices g = 0 by simpa [this] using hy
  refine hnd g fun z ↦ ?_
  obtain ⟨m, hm, u, hu, rfl⟩ := exists_mem_negativeNilradical_add_mem_borelSubalgebra H b z
  rw [← LieSubalgebra.mem_toSubmodule, borelSubalgebra_toSubmodule, Submodule.mem_sup] at hu
  obtain ⟨u, hu, n, hn, rfl⟩ := hu
  have hng : Φ n g = 0 := by
    have h := LinearMap.BilinForm.mem_orthogonal_iff.1 hx n hn
    rwa [map_add, hΦ.apply_eq_zero_of_mem_positiveNilradical_of_mem_borelSubalgebra b hn hy,
      add_zero] at h
  rw [mem_negativeNilradical] at hg hm
  have hmg : Φ m g = 0 :=
    hΦ.apply_eq_zero_of_mem_rootSpaceSpan_of_neg_notMem hm hg fun _ hα ↦ Set.disjoint_left.1
      (disjoint_posRoots_negRoots _ b) (neg_mem_posRoots_of_mem_negRoots b hα)
  simp [hmg, hng, hΦ.apply_eq_zero_of_mem_cartan_of_mem_rootSpaceSpan hu hg]

end LinearMap.BilinForm.lieInvariant
