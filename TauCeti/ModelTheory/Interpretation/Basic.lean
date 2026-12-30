/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Definability
public import TauCeti.ModelTheory.Quotients

/-!
# First-order interpretations on definable quotients

An interpretation `TauCeti.ModelTheory.Interpretation L_A L_B A B m` of an `L_B`-structure `B` in
an `L_A`-structure `A` of arity `m` consists of a finite tuple of parameters in `A`, a domain
`D ⊆ Aᵐ`, and a surjection `toFun : D → B` whose kernel `E` and the pullbacks of every relation
and function graph of `L_B` are definable over the recorded parameters. Definability of `D` itself
follows from definability of `E` by reflexivity (`Interpretation.definable_domain`). No definable
choice of representatives is required.

The structure carries no redundant setoid or off-domain data: `toFun` is defined only on `D`, the
kernel equivalence is `Setoid.ker I.toFun`, the quotient `Quotient I.setoid` is canonically in
bijection with `B` via `I.equiv`, and transporting the `L_B`-structure back along `I.equiv.symm`
yields `I.quotientStructure` and the `L_B`-isomorphism `I.quotientEquiv`. Two interpretations of
the same target `B` (possibly over different ambient structures and with different arities) are
compared via `Interpretation.quotientEquivQuotient`.

## Main definitions

* `TauCeti.ModelTheory.Interpretation`: an interpretation of `B` in `A` on a definable quotient.
* `TauCeti.ModelTheory.Interpretation.setoid`, `equiv`, `quotientStructure`, `quotientEquiv`:
  the kernel setoid, bijection with `B`, transported `L_B`-structure, and `L_B`-isomorphism.
* `TauCeti.ModelTheory.Interpretation.quotientEquivQuotient`: the canonical `L_B`-isomorphism
  between the quotients of any two interpretations of the same target `B`.
* `TauCeti.ModelTheory.Interpretation.ofQuotient`: constructs an interpretation from a setoid `s`
  on a domain and a bijection `Quotient s ≃ B` with definable kernel and symbol graphs.
* `TauCeti.ModelTheory.Interpretation.ofDefinableGraphs`: builds an interpretation of `Quotient s`
  (endowed with `Setoid.structureOfInvariantGraphs` from `TauCeti.ModelTheory.Quotients`) from
  definable, invariant relation and total, single-valued function graphs.
* `TauCeti.ModelTheory.Interpretation.enlargeParams`: enlarges the recorded parameter tuple without
  changing the domain, quotient map, or quotient structure.
* `TauCeti.ModelTheory.Interpretation.mapEquiv`: transports an interpretation along an
  `L_B`-isomorphism of the target.
* `TauCeti.ModelTheory.Interpretation.id`: the identity interpretation of a structure in itself.

## Main results

* `TauCeti.ModelTheory.Interpretation.definable_domain`: the domain of an interpretation is
  definable over `I.paramSet`, derived from `definable_kernel` by reflexivity.
* `TauCeti.ModelTheory.Interpretation.definable_quotientEquivQuotient_graph_of_reidx`:
  definability of the representative graph of `quotientEquivQuotient` when a coordinate reindexing
  identifies two interpretations of the same target.

## References

* W. Hodges, *Model Theory*, Cambridge University Press, 1993, §5.3 (interpretations and
  composition).
-/

public section

universe u₁ v₁ u₂ v₂ u₃ v₃ w₁ w₂ w₃

open FirstOrder FirstOrder.Language Set

namespace TauCeti.ModelTheory

/-- An interpretation of an `L_B`-structure `B` in an `L_A`-structure `A` on a definable quotient
of a subset of `Aᵐ`. It records a finite parameter tuple `params`, a domain `domain ⊆ Aᵐ`, and a
surjection `toFun : domain → B` whose kernel equivalence and pulled-back relation and function
graphs are all definable over `params`. Definability of `domain` follows from `definable_kernel`
via reflexivity (`Interpretation.definable_domain`). -/
structure Interpretation (L_A : Language.{u₁, v₁}) (L_B : Language.{u₂, v₂})
    (A : Type w₁) (B : Type w₂) [L_A.Structure A] [L_B.Structure B] (m : ℕ) where
  /-- The recorded finite tuple of parameters in `A`. -/
  params : List A
  /-- The domain of legal representative tuples (definable by `definable_domain`). -/
  domain : Set (Fin m → A)
  /-- The quotient map sending each legal representative tuple to the element of `B` it names. -/
  toFun : domain → B
  /-- Every element of `B` has at least one representative in `domain`. -/
  surjective : Function.Surjective toFun
  /-- The kernel equivalence on `domain` is definable over `params`. -/
  definable_kernel : {a : A | a ∈ params}.Definable L_A
    {w : Fin m ⊕ Fin m → A |
      ∃ (hx : w ∘ Sum.inl ∈ domain) (hy : w ∘ Sum.inr ∈ domain),
        toFun ⟨w ∘ Sum.inl, hx⟩ = toFun ⟨w ∘ Sum.inr, hy⟩}
  /-- The pullback of every relation of `L_B` to `domain` is definable over `params`. -/
  definable_rel : ∀ {n : ℕ} (R : L_B.Relations n),
    {a : A | a ∈ params}.Definable L_A
      {w : Fin n × Fin m → A |
        ∃ h : ∀ i, (fun j => w (i, j)) ∈ domain,
          Structure.RelMap R fun i => toFun ⟨fun j => w (i, j), h i⟩}
  /-- The pullback of every function graph of `L_B` to `domain` is definable over `params`. -/
  definable_fun : ∀ {n : ℕ} (f : L_B.Functions n),
    {a : A | a ∈ params}.Definable L_A
      {w : (Fin n ⊕ Unit) × Fin m → A |
        ∃ (h : ∀ i, (fun j => w (.inl i, j)) ∈ domain) (hy : (fun j => w (.inr (), j)) ∈ domain),
          Structure.funMap f (fun i => toFun ⟨fun j => w (.inl i, j), h i⟩) =
            toFun ⟨fun j => w (.inr (), j), hy⟩}

namespace Interpretation

variable {L_A : Language.{u₁, v₁}} {L_B : Language.{u₂, v₂}}
  {A : Type w₁} {B : Type w₂} {C : Type w₃}
  [L_A.Structure A] [L_B.Structure B] [L_B.Structure C]
  {m m₁ m₂ : ℕ} (I : Interpretation L_A L_B A B m)

/-- Extensionality for interpretations: an interpretation of arity `m` is determined by its
parameter tuple, domain, and quotient map. -/
@[ext]
theorem ext {I₁ I₂ : Interpretation L_A L_B A B m}
    (hp : I₁.params = I₂.params) (hd : I₁.domain = I₂.domain) (hf : HEq I₁.toFun I₂.toFun) :
    I₁ = I₂ := by
  cases I₁
  cases I₂
  cases hp
  cases hd
  cases eq_of_heq hf
  rfl

/-- The set of recorded parameters of an interpretation. -/
def paramSet : Set A := {a : A | a ∈ I.params}

/-- Membership in `I.paramSet` is membership in `I.params`. -/
@[simp]
theorem mem_paramSet {a : A} : a ∈ I.paramSet ↔ a ∈ I.params := Iff.rfl

/-- The recorded parameter set of an interpretation is finite. -/
theorem finite_paramSet : I.paramSet.Finite := I.params.finite_toSet

/-- The kernel equivalence of `I` as a subset of `Aᵐ × Aᵐ`. -/
def kernelSet : Set (Fin m ⊕ Fin m → A) :=
  {w | ∃ (hx : w ∘ Sum.inl ∈ I.domain) (hy : w ∘ Sum.inr ∈ I.domain),
    I.toFun ⟨w ∘ Sum.inl, hx⟩ = I.toFun ⟨w ∘ Sum.inr, hy⟩}

/-- Membership characterization for `I.kernelSet`. -/
@[simp]
theorem mem_kernelSet {w : Fin m ⊕ Fin m → A} :
    w ∈ I.kernelSet ↔ ∃ (hx : w ∘ Sum.inl ∈ I.domain) (hy : w ∘ Sum.inr ∈ I.domain),
      I.toFun ⟨w ∘ Sum.inl, hx⟩ = I.toFun ⟨w ∘ Sum.inr, hy⟩ := Iff.rfl

/-- The kernel equivalence set is definable over `I.paramSet`. -/
theorem definable_kernelSet : I.paramSet.Definable L_A I.kernelSet := I.definable_kernel

/-- The domain of an interpretation is definable over `I.paramSet`, obtained by pulling back the
kernel along the diagonal using reflexivity. -/
theorem definable_domain : I.paramSet.Definable L_A I.domain := by
  have heq : I.domain = (fun x : Fin m → A => x ∘ Sum.elim id id) ⁻¹' I.kernelSet := by
    ext x
    simp only [mem_preimage, mem_kernelSet, Function.comp_def, Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun hx => ⟨hx, hx, trivial⟩, fun ⟨hx, _, _⟩ => hx⟩
  rw [heq]
  exact I.definable_kernel.preimage_comp (Sum.elim id id)

/-- The pulled-back graph of an `n`-ary relation symbol `R` of `L_B` on representatives. -/
def relGraph {n : ℕ} (R : L_B.Relations n) : Set (Fin n × Fin m → A) :=
  {w | ∃ h : ∀ i, (fun j => w (i, j)) ∈ I.domain,
    Structure.RelMap R fun i => I.toFun ⟨fun j => w (i, j), h i⟩}

/-- Membership characterization for `I.relGraph R`. -/
@[simp]
theorem mem_relGraph {n : ℕ} {R : L_B.Relations n} {w : Fin n × Fin m → A} :
    w ∈ I.relGraph R ↔ ∃ h : ∀ i, (fun j => w (i, j)) ∈ I.domain,
      Structure.RelMap R fun i => I.toFun ⟨fun j => w (i, j), h i⟩ := Iff.rfl

/-- The pulled-back graph of every relation symbol is definable over `I.paramSet`. -/
theorem definable_relGraph {n : ℕ} (R : L_B.Relations n) :
    I.paramSet.Definable L_A (I.relGraph R) := I.definable_rel R

/-- The pulled-back graph of an `n`-ary function symbol `f` of `L_B` on representatives. -/
def funGraph {n : ℕ} (f : L_B.Functions n) : Set ((Fin n ⊕ Unit) × Fin m → A) :=
  {w | ∃ (h : ∀ i, (fun j => w (.inl i, j)) ∈ I.domain) (hy : (fun j => w (.inr (), j)) ∈ I.domain),
    Structure.funMap f (fun i => I.toFun ⟨fun j => w (.inl i, j), h i⟩) =
      I.toFun ⟨fun j => w (.inr (), j), hy⟩}

/-- Membership characterization for `I.funGraph f`. -/
@[simp]
theorem mem_funGraph {n : ℕ} {f : L_B.Functions n} {w : (Fin n ⊕ Unit) × Fin m → A} :
    w ∈ I.funGraph f ↔
      ∃ (h : ∀ i, (fun j => w (.inl i, j)) ∈ I.domain) (hy : (fun j => w (.inr (), j)) ∈ I.domain),
        Structure.funMap f (fun i => I.toFun ⟨fun j => w (.inl i, j), h i⟩) =
          I.toFun ⟨fun j => w (.inr (), j), hy⟩ := Iff.rfl

/-- The pulled-back graph of every function symbol is definable over `I.paramSet`. -/
theorem definable_funGraph {n : ℕ} (f : L_B.Functions n) :
    I.paramSet.Definable L_A (I.funGraph f) := I.definable_fun f

/-- The definable kernel equivalence relation on `I.domain`. -/
def setoid : Setoid I.domain := Setoid.ker I.toFun

/-- Two legal representatives are equivalent under `I.setoid` exactly when they name the same
element of `B`. -/
@[simp]
theorem setoid_r_iff {x y : I.domain} : I.setoid.r x y ↔ I.toFun x = I.toFun y := Iff.rfl

/-- The canonical bijection between the definable quotient `Quotient I.setoid` and `B`. -/
noncomputable def equiv : Quotient I.setoid ≃ B :=
  Setoid.quotientKerEquivOfSurjective I.toFun I.surjective

/-- The bijection `I.equiv` sends the class of `x` to `I.toFun x`. -/
@[simp]
theorem equiv_mk (x : I.domain) : I.equiv (Quotient.mk I.setoid x) = I.toFun x := (rfl)

/-- The inverse bijection `I.equiv.symm` sends `I.toFun x` to the class of `x`. -/
@[simp]
theorem equiv_symm_toFun (x : I.domain) :
    I.equiv.symm (I.toFun x) = Quotient.mk I.setoid x :=
  I.equiv.symm_apply_eq.mpr rfl

/-- The `L_B`-structure on `Quotient I.setoid` transported from `B` along `I.equiv`. -/
@[instance_reducible]
noncomputable def quotientStructure : L_B.Structure (Quotient I.setoid) :=
  I.equiv.symm.inducedStructure

/-- The canonical `L_B`-isomorphism between `Quotient I.setoid` (with `I.quotientStructure`)
and `B`. -/
noncomputable def quotientEquiv :
    @Language.Equiv L_B (Quotient I.setoid) B I.quotientStructure _ :=
  letI : L_B.Structure (Quotient I.setoid) := I.quotientStructure
  (I.equiv.symm.inducedStructureEquiv).symm

/-- The underlying bijection of `I.quotientEquiv` is `I.equiv`. -/
@[simp]
theorem toEquiv_quotientEquiv :
    @Language.Equiv.toEquiv L_B (Quotient I.setoid) B I.quotientStructure _ I.quotientEquiv =
      I.equiv := by
  let : L_B.Structure (Quotient I.setoid) := I.quotientStructure
  ext q
  unfold quotientEquiv
  exact congrArg (fun e : B ≃ Quotient I.setoid => e.symm q)
    (Equiv.toEquiv_inducedStructureEquiv (L := L_B) I.equiv.symm)

/-- The isomorphism `I.quotientEquiv` agrees with `I.equiv` on every quotient element. -/
@[simp low]
theorem quotientEquiv_apply (q : Quotient I.setoid) :
    I.quotientEquiv q = I.equiv q :=
  congrArg (fun e : Quotient I.setoid ≃ B => e q) I.toEquiv_quotientEquiv

/-- The inverse isomorphism `I.quotientEquiv.symm` agrees with `I.equiv.symm` on every element of
`B`. -/
@[simp low]
theorem quotientEquiv_symm_apply (b : B) :
    letI : L_B.Structure (Quotient I.setoid) := I.quotientStructure
    I.quotientEquiv.symm b = I.equiv.symm b := by
  let : L_B.Structure (Quotient I.setoid) := I.quotientStructure
  exact congrArg (fun e : Quotient I.setoid ≃ B => e.symm b) I.toEquiv_quotientEquiv

section QuotientEquivQuotient

variable {L_C : Language.{u₃, v₃}} {D : Type*} [L_C.Structure D]

/-- The canonical `L_B`-isomorphism between the quotients of two interpretations `I₁` and `I₂` of
the same target structure `B`, possibly over different ambient structures and with different
arities. -/
noncomputable def quotientEquivQuotient
    (I₁ : Interpretation L_A L_B A B m₁) (I₂ : Interpretation L_C L_B D B m₂) :
    @Language.Equiv L_B (Quotient I₁.setoid) (Quotient I₂.setoid)
      I₁.quotientStructure I₂.quotientStructure :=
  letI : L_B.Structure (Quotient I₁.setoid) := I₁.quotientStructure
  letI : L_B.Structure (Quotient I₂.setoid) := I₂.quotientStructure
  I₂.quotientEquiv.symm.comp I₁.quotientEquiv

/-- Characterization of `quotientEquivQuotient` in terms of `quotientEquiv`. -/
@[simp]
theorem quotientEquiv_quotientEquivQuotient
    (I₁ : Interpretation L_A L_B A B m₁) (I₂ : Interpretation L_C L_B D B m₂)
    (q : Quotient I₁.setoid) :
    I₂.quotientEquiv (I₁.quotientEquivQuotient I₂ q) = I₁.quotientEquiv q := by
  let : L_B.Structure (Quotient I₁.setoid) := I₁.quotientStructure
  let : L_B.Structure (Quotient I₂.setoid) := I₂.quotientStructure
  unfold quotientEquivQuotient
  exact I₂.quotientEquiv.apply_symm_apply _

/-- Two representative classes match under `quotientEquivQuotient` exactly when they name the
same element of `B`. -/
@[simp]
theorem quotientEquivQuotient_mk_eq_mk_iff
    (I₁ : Interpretation L_A L_B A B m₁) (I₂ : Interpretation L_C L_B D B m₂)
    (x : I₁.domain) (y : I₂.domain) :
    I₁.quotientEquivQuotient I₂ (Quotient.mk I₁.setoid x) = Quotient.mk I₂.setoid y ↔
      I₁.toFun x = I₂.toFun y := by
  let : L_B.Structure (Quotient I₂.setoid) := I₂.quotientStructure
  constructor
  · intro h
    have h' := congrArg I₂.quotientEquiv h
    rw [quotientEquiv_quotientEquivQuotient] at h'
    simpa only [quotientEquiv_apply, equiv_mk] using h'
  · intro h
    apply I₂.quotientEquiv.injective
    rw [quotientEquiv_quotientEquivQuotient]
    simpa only [quotientEquiv_apply, equiv_mk] using h

end QuotientEquivQuotient

/-- If a coordinate reindexing `e : Fin m → Fin m'` characterizes membership in `J.domain` via
`I.domain` and preserves `toFun`, then the representative graph of `J.quotientEquivQuotient I` is
definable over `I.paramSet`. -/
theorem definable_quotientEquivQuotient_graph_of_reidx {m' : ℕ}
    (J : Interpretation L_A L_B A B m') (e : Fin m → Fin m')
    (hdom : ∀ u : Fin m' → A, u ∈ J.domain ↔ u ∘ e ∈ I.domain)
    (hfun : ∀ (u : Fin m' → A) (hu : u ∈ J.domain),
      J.toFun ⟨u, hu⟩ = I.toFun ⟨u ∘ e, (hdom u).1 hu⟩) :
    I.paramSet.Definable L_A
      {w : Fin m' ⊕ Fin m → A |
        ∃ (hx : w ∘ Sum.inl ∈ J.domain) (hy : w ∘ Sum.inr ∈ I.domain),
          J.quotientEquivQuotient I (Quotient.mk J.setoid ⟨w ∘ Sum.inl, hx⟩) =
            Quotient.mk I.setoid ⟨w ∘ Sum.inr, hy⟩} := by
  convert I.definable_kernelSet.preimage_comp (Sum.map e id) using 1
  ext w
  simp only [mem_ofPred_eq, mem_preimage, mem_kernelSet, quotientEquivQuotient_mk_eq_mk_iff,
    Function.comp_def, Sum.map_inl, Sum.map_inr, id_eq]
  exact ⟨fun ⟨hx, hy, heq⟩ =>
      ⟨(hdom (w ∘ Sum.inl)).1 hx, hy, (hfun (w ∘ Sum.inl) hx).symm.trans heq⟩,
    fun ⟨hx, hy, heq⟩ => ⟨(hdom (w ∘ Sum.inl)).2 hx, hy,
      (hfun (w ∘ Sum.inl) ((hdom (w ∘ Sum.inl)).2 hx)).trans heq⟩⟩

/-- Membership in `I.relGraph R` is invariant under replacing representatives by
`I.setoid`-equivalent ones. -/
theorem relGraph_congr {n : ℕ} (R : L_B.Relations n) {x y : Fin n → I.domain}
    (h : ∀ i, I.setoid.r (x i) (y i)) :
    (fun p : Fin n × Fin m => (x p.1).val p.2) ∈ I.relGraph R ↔
      (fun p : Fin n × Fin m => (y p.1).val p.2) ∈ I.relGraph R := by
  have heq : (fun i => I.toFun (x i)) = fun i => I.toFun (y i) := funext h
  simp only [mem_relGraph]
  exact ⟨fun ⟨_, hr⟩ => ⟨fun i => (y i).property, heq ▸ hr⟩,
    fun ⟨_, hr⟩ => ⟨fun i => (x i).property, heq.symm ▸ hr⟩⟩

/-- Membership in `I.funGraph f` is invariant under replacing input and output representatives by
`I.setoid`-equivalent ones. -/
theorem funGraph_congr {n : ℕ} (f : L_B.Functions n) {x₁ x₂ : Fin n → I.domain} {y₁ y₂ : I.domain}
    (hx : ∀ i, I.setoid.r (x₁ i) (x₂ i)) (hy : I.setoid.r y₁ y₂) :
    (fun p : (Fin n ⊕ Unit) × Fin m => (Sum.elim x₁ (fun _ => y₁) p.1).val p.2) ∈ I.funGraph f ↔
    (fun p : (Fin n ⊕ Unit) × Fin m => (Sum.elim x₂ (fun _ => y₂) p.1).val p.2) ∈ I.funGraph f := by
  have hxeq : (fun i => I.toFun (x₁ i)) = fun i => I.toFun (x₂ i) := funext hx
  have hyeq : I.toFun y₁ = I.toFun y₂ := hy
  simp only [mem_funGraph, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun ⟨_, _, hf⟩ =>
      ⟨fun i => (x₂ i).property, y₂.property, by simpa only [hxeq, hyeq] using hf⟩,
    fun ⟨_, _, hf⟩ =>
      ⟨fun i => (x₁ i).property, y₁.property, by simpa only [← hxeq, ← hyeq] using hf⟩⟩

/-- Totality of interpreted function graphs: for every `L_B`-function symbol `f` and legal input
tuple `x`, there exists an output representative `y ∈ I.domain` related to `x` by `I.funGraph f`. -/
theorem exists_funGraph {n : ℕ} (f : L_B.Functions n) (x : Fin n → I.domain) :
    ∃ y : I.domain,
      (fun p : (Fin n ⊕ Unit) × Fin m => (Sum.elim x (fun _ => y) p.1).val p.2) ∈
        I.funGraph f := by
  obtain ⟨y, hy⟩ := I.surjective (Structure.funMap f fun i => I.toFun (x i))
  exact ⟨y, fun i => (x i).property, y.property, hy.symm⟩

/-- Single-valuedness of interpreted function graphs modulo `I.setoid`: any two output
representatives for the same input tuple are `I.setoid`-equivalent. -/
theorem setoid_r_of_mem_funGraph {n : ℕ} (f : L_B.Functions n) (x : Fin n → I.domain)
    {y₁ y₂ : I.domain}
    (h₁ : (fun p : (Fin n ⊕ Unit) × Fin m => (Sum.elim x (fun _ => y₁) p.1).val p.2) ∈
      I.funGraph f)
    (h₂ : (fun p : (Fin n ⊕ Unit) × Fin m => (Sum.elim x (fun _ => y₂) p.1).val p.2) ∈
      I.funGraph f) : I.setoid.r y₁ y₂ := by
  rcases h₁ with ⟨_, _, hf₁⟩
  rcases h₂ with ⟨_, _, hf₂⟩
  exact hf₁.symm.trans hf₂

/-! ### Constructors and transformations -/

/-- Build an interpretation from a domain `D`, a definable setoid `s` on `D`, a bijection
`e : Quotient s ≃ B`, and definability of the pulled-back kernel, relation, and function graphs.
Definability of `D` follows from `hker` by reflexivity. -/
def ofQuotient (params : List A) (domain : Set (Fin m → A))
    (s : Setoid domain) (e : Quotient s ≃ B)
    (hker : {a : A | a ∈ params}.Definable L_A
      {w : Fin m ⊕ Fin m → A |
        ∃ (hx : w ∘ Sum.inl ∈ domain) (hy : w ∘ Sum.inr ∈ domain),
          s.r ⟨w ∘ Sum.inl, hx⟩ ⟨w ∘ Sum.inr, hy⟩})
    (hrel : ∀ {n : ℕ} (R : L_B.Relations n),
      {a : A | a ∈ params}.Definable L_A
        {w : Fin n × Fin m → A |
          ∃ h : ∀ i, (fun j => w (i, j)) ∈ domain,
            Structure.RelMap R fun i => e (Quotient.mk s ⟨fun j => w (i, j), h i⟩)})
    (hfun : ∀ {n : ℕ} (f : L_B.Functions n),
      {a : A | a ∈ params}.Definable L_A
        {w : (Fin n ⊕ Unit) × Fin m → A |
          ∃ (h : ∀ i, (fun j => w (.inl i, j)) ∈ domain)
            (hy : (fun j => w (.inr (), j)) ∈ domain),
            Structure.funMap f (fun i => e (Quotient.mk s ⟨fun j => w (.inl i, j), h i⟩)) =
              e (Quotient.mk s ⟨fun j => w (.inr (), j), hy⟩)}) :
    Interpretation L_A L_B A B m where
  params := params
  domain := domain
  toFun x := e (Quotient.mk s x)
  surjective := e.surjective.comp Quotient.mk_surjective
  definable_kernel := by
    convert hker using 1
    ext w
    simp only [mem_ofPred_eq, e.injective.eq_iff, Quotient.eq]
  definable_rel := hrel
  definable_fun := hfun

section OfQuotient

variable (params : List A) (domain : Set (Fin m → A))
  (s : Setoid domain) (e : Quotient s ≃ B)
  (hker : {a : A | a ∈ params}.Definable L_A
    {w : Fin m ⊕ Fin m → A |
      ∃ (hx : w ∘ Sum.inl ∈ domain) (hy : w ∘ Sum.inr ∈ domain),
        s.r ⟨w ∘ Sum.inl, hx⟩ ⟨w ∘ Sum.inr, hy⟩})
  (hrel : ∀ {n : ℕ} (R : L_B.Relations n),
    {a : A | a ∈ params}.Definable L_A
      {w : Fin n × Fin m → A |
        ∃ h : ∀ i, (fun j => w (i, j)) ∈ domain,
          Structure.RelMap R fun i => e (Quotient.mk s ⟨fun j => w (i, j), h i⟩)})
  (hfun : ∀ {n : ℕ} (f : L_B.Functions n),
    {a : A | a ∈ params}.Definable L_A
      {w : (Fin n ⊕ Unit) × Fin m → A |
        ∃ (h : ∀ i, (fun j => w (.inl i, j)) ∈ domain)
          (hy : (fun j => w (.inr (), j)) ∈ domain),
          Structure.funMap f (fun i => e (Quotient.mk s ⟨fun j => w (.inl i, j), h i⟩)) =
            e (Quotient.mk s ⟨fun j => w (.inr (), j), hy⟩)})

@[simp]
theorem params_ofQuotient :
    (ofQuotient params domain s e hker hrel hfun).params = params := (rfl)

@[simp]
theorem domain_ofQuotient :
    (ofQuotient params domain s e hker hrel hfun).domain = domain := (rfl)

@[simp]
theorem toFun_ofQuotient (x : Fin m → A) (hx : x ∈ domain) :
    (ofQuotient params domain s e hker hrel hfun).toFun
      ⟨x, by simpa using hx⟩ = e (Quotient.mk s ⟨x, hx⟩) := (rfl)

end OfQuotient

/-- Build an interpretation of `Quotient s` (endowed with `Setoid.structureOfInvariantGraphs`)
from a definable equivalence relation, definable `s`-invariant relation pullbacks, and definable
`s`-invariant total single-valued function graphs. Definability of `domain` follows from `hker` by
reflexivity. -/
noncomputable def ofDefinableGraphs (params : List A) (domain : Set (Fin m → A))
    (s : Setoid domain)
    (hker : {a : A | a ∈ params}.Definable L_A
      {w : Fin m ⊕ Fin m → A |
        ∃ (hx : w ∘ Sum.inl ∈ domain) (hy : w ∘ Sum.inr ∈ domain),
          s.r ⟨w ∘ Sum.inl, hx⟩ ⟨w ∘ Sum.inr, hy⟩})
    (relRep : ∀ {n : ℕ}, L_B.Relations n → (Fin n → domain) → Prop)
    (hrel_congr : ∀ {n : ℕ} (R : L_B.Relations n) (x y : Fin n → domain),
      (∀ i, s.r (x i) (y i)) → relRep R x = relRep R y)
    (hrel_def : ∀ {n : ℕ} (R : L_B.Relations n),
      {a : A | a ∈ params}.Definable L_A
        {w : Fin n × Fin m → A |
          ∃ h : ∀ i, (fun j => w (i, j)) ∈ domain, relRep R fun i => ⟨fun j => w (i, j), h i⟩})
    (funRep : ∀ {n : ℕ}, L_B.Functions n → (Fin n → domain) → domain → Prop)
    (hfun_congr : ∀ {n : ℕ} (f : L_B.Functions n) (x₁ x₂ : Fin n → domain) (y₁ y₂ : domain),
      (∀ i, s.r (x₁ i) (x₂ i)) → s.r y₁ y₂ → (funRep f x₁ y₁ ↔ funRep f x₂ y₂))
    (hfun_tot : ∀ {n : ℕ} (f : L_B.Functions n) (x : Fin n → domain), ∃ y, funRep f x y)
    (hfun_uniq : ∀ {n : ℕ} (f : L_B.Functions n) (x : Fin n → domain) (y₁ y₂ : domain),
      funRep f x y₁ → funRep f x y₂ → s.r y₁ y₂)
    (hfun_def : ∀ {n : ℕ} (f : L_B.Functions n),
      {a : A | a ∈ params}.Definable L_A
        {w : (Fin n ⊕ Unit) × Fin m → A |
          ∃ (h : ∀ i, (fun j => w (.inl i, j)) ∈ domain) (hy : (fun j => w (.inr (), j)) ∈ domain),
            funRep f (fun i => ⟨fun j => w (.inl i, j), h i⟩) ⟨fun j => w (.inr (), j), hy⟩}) :
    @Interpretation L_A L_B A (Quotient s) _
      (s.structureOfInvariantGraphs relRep hrel_congr funRep hfun_congr hfun_tot hfun_uniq) m := by
  letI : L_B.Structure (Quotient s) :=
    s.structureOfInvariantGraphs relRep hrel_congr funRep hfun_congr hfun_tot hfun_uniq
  refine ofQuotient params domain s (Equiv.refl (Quotient s)) hker ?_ ?_
  · intro n R
    convert hrel_def R using 1
    ext w
    exact exists_congr fun h =>
      Setoid.relMap_structureOfInvariantGraphs_mk s relRep hrel_congr funRep hfun_congr hfun_tot
        hfun_uniq R _
  · intro n f
    convert hfun_def f using 1
    ext w
    exact exists_congr fun h => exists_congr fun hy =>
      Setoid.funMap_structureOfInvariantGraphs_mk_iff s relRep hrel_congr funRep hfun_congr
        hfun_tot hfun_uniq f _ _

section OfDefinableGraphs

variable (params : List A) (domain : Set (Fin m → A)) (s : Setoid domain)
  (hker : {a : A | a ∈ params}.Definable L_A
    {w : Fin m ⊕ Fin m → A |
      ∃ (hx : w ∘ Sum.inl ∈ domain) (hy : w ∘ Sum.inr ∈ domain),
        s.r ⟨w ∘ Sum.inl, hx⟩ ⟨w ∘ Sum.inr, hy⟩})
  (relRep : ∀ {n : ℕ}, L_B.Relations n → (Fin n → domain) → Prop)
  (hrel_congr : ∀ {n : ℕ} (R : L_B.Relations n) (x y : Fin n → domain),
    (∀ i, s.r (x i) (y i)) → relRep R x = relRep R y)
  (hrel_def : ∀ {n : ℕ} (R : L_B.Relations n),
    {a : A | a ∈ params}.Definable L_A
      {w : Fin n × Fin m → A |
        ∃ h : ∀ i, (fun j => w (i, j)) ∈ domain, relRep R fun i => ⟨fun j => w (i, j), h i⟩})
  (funRep : ∀ {n : ℕ}, L_B.Functions n → (Fin n → domain) → domain → Prop)
  (hfun_congr : ∀ {n : ℕ} (f : L_B.Functions n) (x₁ x₂ : Fin n → domain) (y₁ y₂ : domain),
    (∀ i, s.r (x₁ i) (x₂ i)) → s.r y₁ y₂ → (funRep f x₁ y₁ ↔ funRep f x₂ y₂))
  (hfun_tot : ∀ {n : ℕ} (f : L_B.Functions n) (x : Fin n → domain), ∃ y, funRep f x y)
  (hfun_uniq : ∀ {n : ℕ} (f : L_B.Functions n) (x : Fin n → domain) (y₁ y₂ : domain),
    funRep f x y₁ → funRep f x y₂ → s.r y₁ y₂)
  (hfun_def : ∀ {n : ℕ} (f : L_B.Functions n),
    {a : A | a ∈ params}.Definable L_A
      {w : (Fin n ⊕ Unit) × Fin m → A |
        ∃ (h : ∀ i, (fun j => w (.inl i, j)) ∈ domain) (hy : (fun j => w (.inr (), j)) ∈ domain),
          funRep f (fun i => ⟨fun j => w (.inl i, j), h i⟩) ⟨fun j => w (.inr (), j), hy⟩})

@[simp]
theorem params_ofDefinableGraphs :
    letI := s.structureOfInvariantGraphs relRep hrel_congr funRep hfun_congr hfun_tot hfun_uniq
    (ofDefinableGraphs params domain s hker relRep hrel_congr hrel_def funRep hfun_congr
      hfun_tot hfun_uniq hfun_def).params = params := (rfl)

@[simp]
theorem domain_ofDefinableGraphs :
    letI := s.structureOfInvariantGraphs relRep hrel_congr funRep hfun_congr hfun_tot hfun_uniq
    (ofDefinableGraphs params domain s hker relRep hrel_congr hrel_def funRep hfun_congr
      hfun_tot hfun_uniq hfun_def).domain = domain := (rfl)

@[simp]
theorem toFun_ofDefinableGraphs (x : Fin m → A) (hx : x ∈ domain) :
    letI := s.structureOfInvariantGraphs relRep hrel_congr funRep hfun_congr hfun_tot hfun_uniq
    (ofDefinableGraphs params domain s hker relRep hrel_congr hrel_def funRep hfun_congr
      hfun_tot hfun_uniq hfun_def).toFun ⟨x, by simpa using hx⟩ = Quotient.mk s ⟨x, hx⟩ := (rfl)

end OfDefinableGraphs

/-- Enlarge the recorded parameter tuple of an interpretation without changing its domain,
quotient map, or quotient structure (witnessed by
`I.quotientEquivQuotient (I.enlargeParams p hp)`). -/
def enlargeParams (p : List A) (hp : ∀ a ∈ I.params, a ∈ p) : Interpretation L_A L_B A B m where
  params := p
  domain := I.domain
  toFun := I.toFun
  surjective := I.surjective
  definable_kernel := I.definable_kernel.mono hp
  definable_rel R := (I.definable_rel R).mono hp
  definable_fun f := (I.definable_fun f).mono hp

@[simp]
theorem params_enlargeParams (p : List A) (hp : ∀ a ∈ I.params, a ∈ p) :
    (I.enlargeParams p hp).params = p := (rfl)

@[simp]
theorem domain_enlargeParams (p : List A) (hp : ∀ a ∈ I.params, a ∈ p) :
    (I.enlargeParams p hp).domain = I.domain := (rfl)

@[simp]
theorem toFun_enlargeParams (p : List A) (hp : ∀ a ∈ I.params, a ∈ p)
    (x : Fin m → A) (hx : x ∈ I.domain) :
    (I.enlargeParams p hp).toFun ⟨x, by simpa using hx⟩ = I.toFun ⟨x, hx⟩ := (rfl)

/-- The canonical quotient isomorphism `I.quotientEquivQuotient (I.enlargeParams p hp)` acts as
the identity on representative classes. -/
@[simp]
theorem quotientEquivQuotient_enlargeParams_mk (p : List A) (hp : ∀ a ∈ I.params, a ∈ p)
    (x : Fin m → A) (hx : x ∈ I.domain) :
    I.quotientEquivQuotient (I.enlargeParams p hp) (Quotient.mk I.setoid ⟨x, hx⟩) =
      Quotient.mk (I.enlargeParams p hp).setoid ⟨x, by simpa using hx⟩ :=
  (quotientEquivQuotient_mk_eq_mk_iff I (I.enlargeParams p hp) ⟨x, hx⟩
    ⟨x, by simpa using hx⟩).2 rfl

/-- Transport an interpretation along an `L_B`-isomorphism `e : B ≃[L_B] C` of the target. -/
def mapEquiv (e : B ≃[L_B] C) : Interpretation L_A L_B A C m where
  params := I.params
  domain := I.domain
  toFun x := e (I.toFun x)
  surjective := e.surjective.comp I.surjective
  definable_kernel := by
    convert I.definable_kernel using 1
    ext w
    simp [e.injective.eq_iff]
  definable_rel R := by
    convert I.definable_rel R using 1
    ext w
    exact exists_congr fun h => e.map_rel R _
  definable_fun f := by
    convert I.definable_fun f using 1
    ext w
    exact exists_congr fun h => exists_congr fun hy => by
      rw [← Function.comp_def e, ← e.map_fun f _, e.injective.eq_iff]

@[simp]
theorem params_mapEquiv (e : B ≃[L_B] C) : (I.mapEquiv e).params = I.params := (rfl)

@[simp]
theorem domain_mapEquiv (e : B ≃[L_B] C) : (I.mapEquiv e).domain = I.domain := (rfl)

@[simp]
theorem toFun_mapEquiv (e : B ≃[L_B] C) (x : Fin m → A) (hx : x ∈ I.domain) :
    (I.mapEquiv e).toFun ⟨x, by simpa using hx⟩ = e (I.toFun ⟨x, hx⟩) := (rfl)

/-- The identity interpretation of a structure `A` in itself: arity `1`, no parameters, domain
`Set.univ`, and equality kernel. -/
protected def id (L : Language.{u₁, v₁}) (A : Type w₁) [L.Structure A] :
    Interpretation L L A A 1 where
  params := []
  domain := univ
  toFun x := x.val 0
  surjective a := ⟨⟨fun _ => a, trivial⟩, rfl⟩
  definable_kernel := by
    convert (DefinableFun.proj L (i := Sum.inl (0 : Fin 1))).ofPred_eq
      (DefinableFun.proj L (i := Sum.inr (0 : Fin 1))) using 1
    ext w
    simp
  definable_rel R := by
    refine (empty_definable_iff.2 ⟨R.formula fun i => Term.var (i, 0), ?_⟩).mono (empty_subset _)
    ext w
    simp only [mem_ofPred_eq, Formula.realize_rel, Term.realize_var, mem_univ, exists_const]
  definable_fun f := by
    convert ((DefinableFun.fun_symbol (M := A) f).of_empty).preimage_comp
      (fun | none => (Sum.inr (), (0 : Fin 1)) | some i => (Sum.inl i, (0 : Fin 1))) using 1
    ext w
    simp [Function.tupleGraph, Function.comp_def]

@[simp]
theorem params_id (L : Language.{u₁, v₁}) (A : Type w₁) [L.Structure A] :
    (Interpretation.id L A).params = [] := (rfl)

@[simp]
theorem domain_id (L : Language.{u₁, v₁}) (A : Type w₁) [L.Structure A] :
    (Interpretation.id L A).domain = univ := (rfl)

@[simp]
theorem toFun_id (L : Language.{u₁, v₁}) (A : Type w₁) [L.Structure A]
    (x : (Interpretation.id L A).domain) : (Interpretation.id L A).toFun x = x.val 0 := (rfl)

end Interpretation

end TauCeti.ModelTheory
