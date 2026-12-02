/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Pairing
public import TauCeti.MeasureTheory.Constructions.BorelSpace.Perm
public import TauCeti.ModelTheory.RelationalConfiguration.Isomorphism
public import TauCeti.SetTheory.Descriptive.BorelAction

/-!
# The universal language and the coding of continuous `S∞`-spaces

The *universal language* `universalLanguage` has no function symbols and exactly one relation
symbol of each arity. Every second countable T₃ space `X` with a jointly continuous action of
`S∞ = Equiv.Perm ℕ` embeds equivariantly into the codes of this language on `ℕ`, by a Borel
injection (Becker and Kechris).

Fix a sequence `S : ℕ → Set X`. Say that a permutation `g` *anchors* a tuple `a : Fin k → ℕ` when
`g (a i) = i` for every `i`. In the code `universalCode S x`, the symbol of arity `m`, with
`Nat.unpair m = (n, k)`, holds of `b : Fin m → ℕ` when some permutation anchoring the first `k`
entries of `b` moves `x` into `S n`; the remaining entries of `b` are ignored, and since
`k ≤ m` (`Nat.unpair_right_le`) a single symbol of each arity carries every pair `(n, k)`.

* The map `x ↦ universalCode S x` is equivariant for the logic action: replacing `x` by `h • x`
  and the anchoring permutation `g` by `g * h` turns the condition at `x` and `h⁻¹ ∘ b` into the
  condition at `h • x` and `b`.
* For open sets `S n` and continuous translations, each coordinate of the code is the indicator
  of an open set, the union of the translates `g⁻¹ • S n` over the anchoring permutations `g`; so
  the coding is Borel.
* For a countable basis `S` of a T₃ space with a jointly continuous action, the coding is
  injective. If `x ≠ y`, choose `S n ∋ x` whose closure misses `y`. The tuple `(0, …, k - 1)` is
  anchored exactly by the pointwise stabilizers of `{0, …, k - 1}`, which shrink to the identity
  (`Equiv.Perm.hasBasis_nhds_one_fixingSubgroup`); if the codes of `x` and `y` agreed, such
  permutations would move `y` into `S n` and, by continuity, put `y` in the closure of `S n`.

So the orbit relation of such a space, with all open sets measurable, is Borel reducible to
isomorphism of codes of the universal language. On a standard Borel space a measurable injection
into the coding space is a measurable embedding (Lusin–Souslin), so a standard Borel such space
embeds equivariantly onto a Borel set of codes, which is isomorphism invariant as the range of an
equivariant map (`TauCeti.RelationalConfiguration.isomorphismInvariant_range`).

## Main definitions

* `TauCeti.RelationalConfiguration.universalLanguage`: one relation symbol of each arity.
* `TauCeti.RelationalConfiguration.universalCode S`: the equivariant coding map defined by `S`.

## Main results

* `TauCeti.RelationalConfiguration.isOpen_setOf_eval_universalCode` and
  `TauCeti.RelationalConfiguration.measurable_universalCode`: for open `S n`, each coordinate is
  open, so the coding is measurable.
* `TauCeti.RelationalConfiguration.universalCode_injective`: for a countable basis `S` of a T₃
  space with a jointly continuous action, the coding is injective.
* `TauCeti.RelationalConfiguration.exists_measurableEmbedding_universalCode`: a continuous
  `S∞`-space that is standard Borel embeds equivariantly into the codes of the universal language.
* `TauCeti.RelationalConfiguration.borelReducible_orbitRel_isoSetoid_universalLanguage`: the orbit
  relation is Borel reducible to isomorphism of codes of the universal language.

## References

* H. Becker and A. S. Kechris, *Borel actions of Polish groups*, arXiv:math/9304208; Bull. Amer.
  Math. Soc. 28 (1993), Theorem 2.1 and Corollary 2.2.
* H. Becker and A. S. Kechris, *The Descriptive Set Theory of Polish Group Actions*, London Math.
  Soc. Lecture Note Ser. 232, Cambridge Univ. Press, 1996, §2.7.
-/

public section

open FirstOrder FirstOrder.Language Set Topology TopologicalSpace

namespace TauCeti.RelationalConfiguration

/-! ### The universal language -/

/-- The universal language: no function symbols and exactly one relation symbol of each arity. -/
@[expose] def universalLanguage : Language.{0, 0} :=
  ⟨fun _ => Empty, fun _ => Unit⟩

instance : universalLanguage.IsRelational := fun _ => inferInstanceAs (IsEmpty Empty)

/-- The universal language has exactly one relation symbol of each arity. -/
instance (n : ℕ) : Unique (universalLanguage.Relations n) :=
  inferInstanceAs (Unique Unit)

instance (n : ℕ) : Countable (universalLanguage.Relations n) :=
  inferInstanceAs (Countable Unit)

/-! ### The coding map -/

variable {X : Type*} [MulAction (Equiv.Perm ℕ) X]

/-- The structure on `ℕ` read by `universalCode S x`: the symbol of arity `m`, with
`Nat.unpair m = (n, k)`, holds of `b` when some permutation sends each of the first `k` entries of
`b` to its index and moves `x` into `S n`. -/
@[instance_reducible]
private def universalStructure (S : ℕ → Set X) (x : X) : universalLanguage.Structure ℕ where
  funMap f := isEmptyElim f
  RelMap {m} _ b := ∃ g : Equiv.Perm ℕ,
    (∀ i : Fin (Nat.unpair m).2, g (b (Fin.castLE (Nat.unpair_right_le m) i)) = i) ∧
      g • x ∈ S (Nat.unpair m).1

open Classical in
private theorem eval_ofStructure_universalStructure_eq_true_iff (S : ℕ → Set X) (x : X) {m : ℕ}
    (R : universalLanguage.Relations m) (b : Fin m → ℕ) :
    (@ofStructure _ _ (universalStructure S x)).eval (atom R b) = true ↔ ∃ g : Equiv.Perm ℕ,
      (∀ i : Fin (Nat.unpair m).2, g (b (Fin.castLE (Nat.unpair_right_le m) i)) = i) ∧
        g • x ∈ S (Nat.unpair m).1 := by
  rw [@eval_ofStructure _ _ (universalStructure S x)]
  exact decide_eq_true_iff

/-- The universal coding defined by a sequence `S` of sets: in the code of `x`, the symbol of
arity `m`, with `Nat.unpair m = (n, k)`, holds of `b : Fin m → ℕ` exactly when some permutation `g`
sends each of the first `k` entries `b i` to its index `i` and moves `x` into `S n`. The map is
equivariant for the logic action. -/
noncomputable def universalCode (S : ℕ → Set X) :
    X →[Equiv.Perm ℕ] RelationalConfiguration universalLanguage ℕ where
  toFun x := @ofStructure _ _ (universalStructure S x)
  map_smul' h x := by
    ext a
    induction a using Atom.induction_atom with
    | h R b =>
      rw [eval_perm_smul, Atom.map_atom, Bool.eq_iff_iff, id_eq,
        eval_ofStructure_universalStructure_eq_true_iff,
        eval_ofStructure_universalStructure_eq_true_iff]
      refine ⟨fun ⟨g, hg, hx⟩ => ⟨g * h, ?_, ?_⟩, fun ⟨g, hg, hx⟩ => ⟨g * h⁻¹, ?_, ?_⟩⟩
      · simpa using hg
      · rwa [mul_smul]
      · simpa using hg
      · rwa [mul_smul, inv_smul_smul]

variable {S : ℕ → Set X}

/-- The value of the universal code at an atom: the symbol of arity `m`, with
`Nat.unpair m = (n, k)`, holds of `b` exactly when some permutation sends each of the first `k`
entries of `b` to its index and moves `x` into `S n`. -/
@[simp]
theorem eval_universalCode_atom_eq_true_iff (x : X) {m : ℕ} (R : universalLanguage.Relations m)
    (b : Fin m → ℕ) :
    (universalCode S x).eval (atom R b) = true ↔ ∃ g : Equiv.Perm ℕ,
      (∀ i : Fin (Nat.unpair m).2, g (b (Fin.castLE (Nat.unpair_right_le m) i)) = i) ∧
        g • x ∈ S (Nat.unpair m).1 :=
  eval_ofStructure_universalStructure_eq_true_iff S x R b

/-! ### Measurability -/

/-- For open sets `S n` and continuous translations, each coordinate of the universal code is the
indicator of an open set: the union of the translates `g⁻¹ • S n` over the permutations `g`
anchoring the tuple. -/
theorem isOpen_setOf_eval_universalCode [TopologicalSpace X]
    [ContinuousConstSMul (Equiv.Perm ℕ) X] (hS : ∀ n, IsOpen (S n))
    (a : Atom universalLanguage ℕ) :
    IsOpen {x | (universalCode S x).eval a = true} := by
  induction a using Atom.induction_atom with
  | @h m R b =>
    have : {x | (universalCode S x).eval (atom R b) = true} =
        ⋃ g ∈ {g : Equiv.Perm ℕ | ∀ i, g (b (Fin.castLE (Nat.unpair_right_le m) i)) = i},
          (g • ·) ⁻¹' S (Nat.unpair m).1 := by
      ext x
      simp
    rw [this]
    exact isOpen_biUnion fun g _ => (hS _).preimage (continuous_const_smul g)

/-- For open sets `S n` and continuous translations, the universal coding is measurable. -/
theorem measurable_universalCode [TopologicalSpace X] [ContinuousConstSMul (Equiv.Perm ℕ) X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (hS : ∀ n, IsOpen (S n)) :
    Measurable (universalCode S) :=
  measurable_iff.2 fun a =>
    measurable_to_bool (isOpen_setOf_eval_universalCode hS a).measurableSet

/-! ### Injectivity -/

/-- For a countable basis `S` of a T₃ space with a jointly continuous action, the universal coding
is injective. -/
theorem universalCode_injective [TopologicalSpace X] [T3Space X]
    [ContinuousSMul (Equiv.Perm ℕ) X] (hS : IsTopologicalBasis (range S)) :
    Function.Injective (universalCode S) := by
  intro x y hxy
  by_contra hne
  -- A closed neighbourhood `C` of `x` misses `y`, and a basic set `S n ∋ x` lies inside `C`.
  obtain ⟨C, ⟨hCx, hCc⟩, hCy⟩ :=
    (closed_nhds_basis x).mem_iff.1 (isOpen_compl_singleton.mem_nhds hne)
  obtain ⟨_, ⟨n, rfl⟩, hxn, hnC⟩ := hS.mem_nhds_iff.1 hCx
  -- The permutations fixing some finite set `F` pointwise keep `y` outside `C`.
  have hy : {g : Equiv.Perm ℕ | g • y ∈ Cᶜ} ∈ 𝓝 1 :=
    (continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
      (by simpa using hCc.isOpen_compl.mem_nhds fun h => hCy h rfl)
  obtain ⟨F, hF, hFy⟩ := Equiv.Perm.hasBasis_nhds_one_fixingSubgroup.mem_iff.1 hy
  obtain ⟨B, hB⟩ := hF.bddAbove
  -- The tuple `(0, …, m - 1)`, with `m = Nat.pair n (B + 1)`, is anchored by the identity, so the
  -- code of `x` holds there; the code of `y` then gives a permutation fixing `{0, …, B}` and
  -- moving `y` into `S n ⊆ C`.
  have hk : (Nat.unpair (Nat.pair n (B + 1))).2 = B + 1 := by simp
  have hcode : (universalCode S x).eval (atom (default : universalLanguage.Relations _)
      (fun j : Fin (Nat.pair n (B + 1)) => (j : ℕ))) =
      (universalCode S y).eval (atom default fun j : Fin (Nat.pair n (B + 1)) => (j : ℕ)) := by
    rw [hxy]
  rw [Bool.eq_iff_iff, eval_universalCode_atom_eq_true_iff,
    eval_universalCode_atom_eq_true_iff] at hcode
  simp only [Fin.val_castLE, Nat.unpair_pair] at hcode
  obtain ⟨g, hg, hgy⟩ := hcode.1 ⟨1, fun _ => rfl, by simpa using hxn⟩
  refine hFy ((mem_fixingSubgroup_iff _).2 fun i hi => ?_) (hnC hgy)
  exact hg ⟨i, by rw [hk]; exact Nat.lt_succ_of_le (hB hi)⟩

/-! ### The universal embedding -/

/-- Every second countable T₃ space with a jointly continuous action of `S∞`, standard Borel with
every open set measurable, embeds equivariantly into the codes of the universal language on `ℕ`
by a measurable embedding. -/
theorem exists_measurableEmbedding_universalCode [TopologicalSpace X]
    [SecondCountableTopology X] [T3Space X] [ContinuousSMul (Equiv.Perm ℕ) X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [StandardBorelSpace X] :
    ∃ S : ℕ → Set X, MeasurableEmbedding (universalCode S) := by
  obtain ⟨S, hS⟩ := exists_seq_basis X
  exact ⟨S, (measurable_universalCode fun n => hS.isOpen (mem_range_self n)).measurableEmbedding
    (universalCode_injective hS)⟩

/-- The orbit relation of a second countable T₃ space with a jointly continuous action of `S∞`,
with every open set measurable, is Borel reducible to isomorphism of codes of the universal
language. -/
theorem borelReducible_orbitRel_isoSetoid_universalLanguage [TopologicalSpace X]
    [SecondCountableTopology X] [T3Space X] [ContinuousSMul (Equiv.Perm ℕ) X] [MeasurableSpace X]
    [OpensMeasurableSpace X] :
    (MulAction.orbitRel (Equiv.Perm ℕ) X).BorelReducible (isoSetoid universalLanguage ℕ) := by
  obtain ⟨S, hS⟩ := exists_seq_basis X
  rw [isoSetoid_eq_orbitRel]
  exact borelReducible_orbitRel (measurable_universalCode fun n => hS.isOpen (mem_range_self n))
    (universalCode_injective hS)

end TauCeti.RelationalConfiguration
