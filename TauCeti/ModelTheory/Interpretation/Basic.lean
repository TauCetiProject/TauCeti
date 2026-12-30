/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.Quotients
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# First-order interpretations on definable quotients

An interpretation `TauCeti.ModelTheory.Interpretation L_A L_B A B m` of an `L_B`-structure `B` in
an `L_A`-structure `A` of arity `m` consists of a finite tuple of parameters in `A`, a definable
domain `D ⊆ Aᵐ`, and a surjection `toFun : D → B` whose kernel `E` and the pullbacks of every
relation and function graph of `L_B` are definable over the recorded parameters. No definable
choice of representatives is required.

The structure carries no redundant setoid or off-domain data: `toFun` is defined only on `D`, the
kernel equivalence is `Setoid.ker I.toFun`, the quotient `Quotient I.setoid` is canonically in
bijection with `B` via `I.equiv`, and transporting the `L_B`-structure back along `I.equiv.symm`
yields `I.quotientStructure` and the `L_B`-isomorphism `I.quotientEquiv`.

## Main definitions

* `TauCeti.ModelTheory.Interpretation`: an interpretation of `B` in `A` on a definable quotient.
* `TauCeti.ModelTheory.Interpretation.setoid`, `equiv`, `quotientStructure`, `quotientEquiv`:
  the kernel setoid, bijection with `B`, transported `L_B`-structure, and `L_B`-isomorphism.
* `TauCeti.ModelTheory.Interpretation.ofQuotient`: constructs an interpretation from a setoid `s`
  on a definable domain and a bijection `Quotient s ≃ B`.
* `TauCeti.ModelTheory.Interpretation.structureOfDefinableGraphs` and `ofDefinableGraphs`: build a
  quotient `L_B`-structure and interpretation from definable, invariant relation and total,
  single-valued function graphs.
* `TauCeti.ModelTheory.Interpretation.enlargeParams`: enlarges the recorded parameter tuple without
  changing the domain or quotient map.
* `TauCeti.ModelTheory.Interpretation.mapEquiv`: transports an interpretation along an
  `L_B`-isomorphism of the target.
* `TauCeti.ModelTheory.Interpretation.id`: the identity interpretation of a structure in itself.

## References

* W. Hodges, *Model Theory*, Cambridge University Press, 1993, §5.3 (interpretations and
  composition).
-/

public section

universe u₁ v₁ u₂ v₂ w₁ w₂ w₃

open FirstOrder FirstOrder.Language Set

namespace TauCeti.ModelTheory

/-- An interpretation of an `L_B`-structure `B` in an `L_A`-structure `A` on a definable quotient
of a subset of `Aᵐ`. It records a finite parameter tuple `params`, a definable domain
`domain ⊆ Aᵐ`, and a surjection `toFun : domain → B` whose kernel equivalence and pulled-back
relation and function graphs are all definable over `params`. -/
structure Interpretation (L_A : Language.{u₁, v₁}) (L_B : Language.{u₂, v₂})
    (A : Type w₁) (B : Type w₂) [L_A.Structure A] [L_B.Structure B] (m : ℕ) where
  /-- The recorded finite tuple of parameters in `A`. -/
  params : List A
  /-- The definable domain of legal representative tuples. -/
  domain : Set (Fin m → A)
  /-- The quotient map sending each legal representative tuple to the element of `B` it names. -/
  toFun : domain → B
  /-- Every element of `B` has at least one representative in `domain`. -/
  surjective : Function.Surjective toFun
  /-- The domain is definable over `params`. -/
  definable_domain : {a : A | a ∈ params}.Definable L_A domain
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
  {m : ℕ} (I : Interpretation L_A L_B A B m)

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

/-- The domain of an interpretation is definable over `I.paramSet`. -/
theorem definable_domain_paramSet : I.paramSet.Definable L_A I.domain := I.definable_domain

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

/-- The isomorphism `I.quotientEquiv` sends the class of `x` to `I.toFun x`. -/
@[simp]
theorem quotientEquiv_mk (x : I.domain) :
    I.quotientEquiv (Quotient.mk I.setoid x) = I.toFun x := by
  have h := congrArg (fun e : Quotient I.setoid ≃ B => e (Quotient.mk I.setoid x))
    I.toEquiv_quotientEquiv
  exact h.trans (I.equiv_mk x)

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
theorem funGraph_unique {n : ℕ} (f : L_B.Functions n) (x : Fin n → I.domain) {y₁ y₂ : I.domain}
    (h₁ : (fun p : (Fin n ⊕ Unit) × Fin m => (Sum.elim x (fun _ => y₁) p.1).val p.2) ∈
      I.funGraph f)
    (h₂ : (fun p : (Fin n ⊕ Unit) × Fin m => (Sum.elim x (fun _ => y₂) p.1).val p.2) ∈
      I.funGraph f) : I.setoid.r y₁ y₂ := by
  rcases h₁ with ⟨_, _, hf₁⟩
  rcases h₂ with ⟨_, _, hf₂⟩
  exact hf₁.symm.trans hf₂

/-! ### Constructors and transformations -/

/-- Build an interpretation from a definable domain `D`, a definable setoid `s` on `D`, a bijection
`e : Quotient s ≃ B`, and definability of the pulled-back kernel, relation, and function graphs. -/
def ofQuotient (params : List A) (domain : Set (Fin m → A))
    (s : Setoid domain) (e : Quotient s ≃ B)
    (hdom : {a : A | a ∈ params}.Definable L_A domain)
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
  surjective b := by
    obtain ⟨x, hx⟩ := Quotient.exists_rep (e.symm b)
    exact ⟨x, by simp [hx]⟩
  definable_domain := hdom
  definable_kernel := by
    convert hker using 1
    ext w
    simp only [mem_ofPred_eq, e.injective.eq_iff, Quotient.eq]
  definable_rel := hrel
  definable_fun := hfun

section OfQuotient

variable (params : List A) (domain : Set (Fin m → A))
  (s : Setoid domain) (e : Quotient s ≃ B)
  (hdom : {a : A | a ∈ params}.Definable L_A domain)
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
    (ofQuotient params domain s e hdom hker hrel hfun).params = params := (rfl)

@[simp]
theorem domain_ofQuotient :
    (ofQuotient params domain s e hdom hker hrel hfun).domain = domain := (rfl)

@[simp]
theorem toFun_ofQuotient (x : Fin m → A) (hx : x ∈ domain) :
    (ofQuotient params domain s e hdom hker hrel hfun).toFun
      ⟨x, by simpa using hx⟩ = e (Quotient.mk s ⟨x, hx⟩) := (rfl)

theorem setoid_r_ofQuotient_iff (x y : Fin m → A) (hx : x ∈ domain) (hy : y ∈ domain) :
    (ofQuotient params domain s e hdom hker hrel hfun).setoid.r
      ⟨x, by simpa using hx⟩ ⟨y, by simpa using hy⟩ ↔ s.r ⟨x, hx⟩ ⟨y, hy⟩ := by
  rw [setoid_r_iff, toFun_ofQuotient (hx := hx), toFun_ofQuotient (hx := hy),
    e.injective.eq_iff, Quotient.eq]

end OfQuotient

/-- Given a setoid `s` on `D`, `s`-invariant relation predicates, and `s`-invariant function
graphs that are total on `D` and single-valued modulo `s`, construct the induced `L_B`-structure on
`Quotient s` without choosing definable representatives. -/
@[instance_reducible]
noncomputable def structureOfDefinableGraphs {D : Type*} (s : Setoid D)
    (relRep : ∀ {n : ℕ}, L_B.Relations n → (Fin n → D) → Prop)
    (hrel_congr : ∀ {n : ℕ} (R : L_B.Relations n) (x y : Fin n → D),
      (∀ i, s.r (x i) (y i)) → relRep R x = relRep R y)
    (funRep : ∀ {n : ℕ}, L_B.Functions n → (Fin n → D) → D → Prop)
    (hfun_congr : ∀ {n : ℕ} (f : L_B.Functions n) (x₁ x₂ : Fin n → D) (y₁ y₂ : D),
      (∀ i, s.r (x₁ i) (x₂ i)) → s.r y₁ y₂ → (funRep f x₁ y₁ ↔ funRep f x₂ y₂))
    (hfun_tot : ∀ {n : ℕ} (f : L_B.Functions n) (x : Fin n → D), ∃ y, funRep f x y)
    (hfun_uniq : ∀ {n : ℕ} (f : L_B.Functions n) (x : Fin n → D) (y₁ y₂ : D),
      funRep f x y₁ → funRep f x y₂ → s.r y₁ y₂) : L_B.Structure (Quotient s) where
  RelMap R q := Quotient.lift (relRep R) (hrel_congr R) (Quotient.finChoice q)
  funMap f q :=
    Quotient.lift (fun x => Quotient.mk s (Classical.choose (hfun_tot f x)))
      (fun x₁ x₂ hx => Quotient.sound <| hfun_uniq f x₁ _ _ (Classical.choose_spec (hfun_tot f x₁))
        ((hfun_congr f x₁ x₂ _ _ hx (s.refl _)).2 (Classical.choose_spec (hfun_tot f x₂))))
      (Quotient.finChoice q)

section DefinableGraphs

variable {D : Type*} (s : Setoid D)
  (relRep : ∀ {n : ℕ}, L_B.Relations n → (Fin n → D) → Prop)
  (hrel_congr : ∀ {n : ℕ} (R : L_B.Relations n) (x y : Fin n → D),
    (∀ i, s.r (x i) (y i)) → relRep R x = relRep R y)
  (funRep : ∀ {n : ℕ}, L_B.Functions n → (Fin n → D) → D → Prop)
  (hfun_congr : ∀ {n : ℕ} (f : L_B.Functions n) (x₁ x₂ : Fin n → D) (y₁ y₂ : D),
    (∀ i, s.r (x₁ i) (x₂ i)) → s.r y₁ y₂ → (funRep f x₁ y₁ ↔ funRep f x₂ y₂))
  (hfun_tot : ∀ {n : ℕ} (f : L_B.Functions n) (x : Fin n → D), ∃ y, funRep f x y)
  (hfun_uniq : ∀ {n : ℕ} (f : L_B.Functions n) (x : Fin n → D) (y₁ y₂ : D),
    funRep f x y₁ → funRep f x y₂ → s.r y₁ y₂)

/-- Evaluation of relation symbols in `structureOfDefinableGraphs` on quotient classes. -/
theorem relMap_structureOfDefinableGraphs_mk {n : ℕ} (R : L_B.Relations n) (x : Fin n → D) :
    @Structure.RelMap L_B (Quotient s)
      (structureOfDefinableGraphs s relRep hrel_congr funRep hfun_congr hfun_tot hfun_uniq)
      n R (fun i => Quotient.mk s (x i)) ↔ relRep R x := by
  let : L_B.Structure (Quotient s) :=
    structureOfDefinableGraphs s relRep hrel_congr funRep hfun_congr hfun_tot hfun_uniq
  change Quotient.lift (relRep R) (hrel_congr R) (Quotient.finChoice fun i => ⟦x i⟧) ↔ relRep R x
  rw [Quotient.finChoice_eq, Quotient.lift_mk]

/-- Evaluation of function symbols in `structureOfDefinableGraphs` is characterized by `funRep`. -/
theorem funMap_structureOfDefinableGraphs_mk_iff {n : ℕ} (f : L_B.Functions n)
    (x : Fin n → D) (y : D) :
    @Structure.funMap L_B (Quotient s)
      (structureOfDefinableGraphs s relRep hrel_congr funRep hfun_congr hfun_tot hfun_uniq)
      n f (fun i => Quotient.mk s (x i)) = Quotient.mk s y ↔ funRep f x y := by
  let : L_B.Structure (Quotient s) :=
    structureOfDefinableGraphs s relRep hrel_congr funRep hfun_congr hfun_tot hfun_uniq
  change Quotient.lift (fun r => Quotient.mk s (Classical.choose (hfun_tot f r))) _
      (Quotient.finChoice fun i => ⟦x i⟧) = ⟦y⟧ ↔ funRep f x y
  rw [Quotient.finChoice_eq, Quotient.lift_mk, Quotient.eq]
  have hspec := Classical.choose_spec (hfun_tot f x)
  exact ⟨fun hr => (hfun_congr f x x _ y (fun i => s.refl (x i)) hr).1 hspec,
    fun hy => hfun_uniq f x _ y hspec hy⟩

end DefinableGraphs

/-- Build an interpretation of `Quotient s` (endowed with `structureOfDefinableGraphs`) from a
definable domain, a definable equivalence relation, definable `s`-invariant relation pullbacks, and
definable `s`-invariant total single-valued function graphs. -/
noncomputable def ofDefinableGraphs (params : List A) (domain : Set (Fin m → A))
    (s : Setoid domain)
    (hdom : {a : A | a ∈ params}.Definable L_A domain)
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
      (structureOfDefinableGraphs s relRep hrel_congr funRep hfun_congr hfun_tot hfun_uniq) m := by
  letI : L_B.Structure (Quotient s) :=
    structureOfDefinableGraphs s relRep hrel_congr funRep hfun_congr hfun_tot hfun_uniq
  refine ofQuotient params domain s (Equiv.refl (Quotient s)) hdom hker ?_ ?_
  · intro n R
    convert hrel_def R using 1
    ext w
    exact exists_congr fun h =>
      relMap_structureOfDefinableGraphs_mk s relRep hrel_congr funRep hfun_congr hfun_tot
        hfun_uniq R _
  · intro n f
    convert hfun_def f using 1
    ext w
    exact exists_congr fun h => exists_congr fun hy =>
      funMap_structureOfDefinableGraphs_mk_iff s relRep hrel_congr funRep hfun_congr hfun_tot
        hfun_uniq f _ _

/-- Enlarge the recorded parameter tuple of an interpretation without changing its domain or
quotient map. -/
def enlargeParams (p : List A) (hp : ∀ a ∈ I.params, a ∈ p) : Interpretation L_A L_B A B m where
  params := p
  domain := I.domain
  toFun := I.toFun
  surjective := I.surjective
  definable_domain := I.definable_domain.mono hp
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

theorem setoid_r_enlargeParams_iff (p : List A) (hp : ∀ a ∈ I.params, a ∈ p)
    (x y : Fin m → A) (hx : x ∈ I.domain) (hy : y ∈ I.domain) :
    (I.enlargeParams p hp).setoid.r ⟨x, by simpa using hx⟩ ⟨y, by simpa using hy⟩ ↔
      I.setoid.r ⟨x, hx⟩ ⟨y, hy⟩ := Iff.rfl

/-- Transport an interpretation along an `L_B`-isomorphism `e : B ≃[L_B] C` of the target. -/
def mapEquiv (e : B ≃[L_B] C) : Interpretation L_A L_B A C m where
  params := I.params
  domain := I.domain
  toFun x := e (I.toFun x)
  surjective := e.surjective.comp I.surjective
  definable_domain := I.definable_domain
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
      change (Structure.funMap f (e ∘ fun i => I.toFun ⟨fun j => w (.inl i, j), h i⟩)) = _ ↔ _
      rw [← e.map_fun f _, e.injective.eq_iff]

@[simp]
theorem params_mapEquiv (e : B ≃[L_B] C) : (I.mapEquiv e).params = I.params := (rfl)

@[simp]
theorem domain_mapEquiv (e : B ≃[L_B] C) : (I.mapEquiv e).domain = I.domain := (rfl)

@[simp]
theorem toFun_mapEquiv (e : B ≃[L_B] C) (x : Fin m → A) (hx : x ∈ I.domain) :
    (I.mapEquiv e).toFun ⟨x, by simpa using hx⟩ = e (I.toFun ⟨x, hx⟩) := (rfl)

theorem setoid_r_mapEquiv_iff (e : B ≃[L_B] C) (x y : Fin m → A)
    (hx : x ∈ I.domain) (hy : y ∈ I.domain) :
    (I.mapEquiv e).setoid.r ⟨x, by simpa using hx⟩ ⟨y, by simpa using hy⟩ ↔
      I.setoid.r ⟨x, hx⟩ ⟨y, hy⟩ := by
  rw [setoid_r_iff, toFun_mapEquiv (hx := hx), toFun_mapEquiv (hx := hy), e.injective.eq_iff,
    setoid_r_iff]

/-- The identity interpretation of a structure `A` in itself: arity `1`, no parameters, domain
`Set.univ`, and equality kernel. -/
protected def id (L : Language.{u₁, v₁}) (A : Type w₁) [L.Structure A] :
    Interpretation L L A A 1 where
  params := []
  domain := univ
  toFun x := x.val 0
  surjective a := ⟨⟨fun _ => a, trivial⟩, rfl⟩
  definable_domain := definable_univ
  definable_kernel := by
    refine (empty_definable_iff.2 ⟨(Term.var (.inl 0)).equal (Term.var (.inr 0)), ?_⟩).mono
      (empty_subset _)
    ext w
    simp [Formula.Realize, Term.equal]
  definable_rel R := by
    refine (empty_definable_iff.2 ⟨R.formula fun i => Term.var (i, 0), ?_⟩).mono (empty_subset _)
    ext w
    simp [Formula.Realize, Relations.formula]
  definable_fun f := by
    refine (empty_definable_iff.2
      ⟨(Term.func f fun i => Term.var (.inl i, 0)).equal (Term.var (.inr (), 0)), ?_⟩).mono
        (empty_subset _)
    ext w
    simp [Formula.Realize, Term.equal]

@[simp]
theorem params_id (L : Language.{u₁, v₁}) (A : Type w₁) [L.Structure A] :
    (Interpretation.id L A).params = [] := (rfl)

@[simp]
theorem domain_id (L : Language.{u₁, v₁}) (A : Type w₁) [L.Structure A] :
    (Interpretation.id L A).domain = univ := (rfl)

@[simp]
theorem toFun_id (L : Language.{u₁, v₁}) (A : Type w₁) [L.Structure A]
    (x : (Interpretation.id L A).domain) : (Interpretation.id L A).toFun x = x.val 0 := (rfl)

theorem setoid_r_id_iff (L : Language.{u₁, v₁}) (A : Type w₁) [L.Structure A]
    {x y : (Interpretation.id L A).domain} :
    (Interpretation.id L A).setoid.r x y ↔ x.val 0 = y.val 0 := Iff.rfl

theorem equiv_mk_id (L : Language.{u₁, v₁}) (A : Type w₁) [L.Structure A]
    (x : (Interpretation.id L A).domain) :
    (Interpretation.id L A).equiv (Quotient.mk (Interpretation.id L A).setoid x) = x.val 0 := (rfl)

theorem quotientEquiv_mk_id (L : Language.{u₁, v₁}) (A : Type w₁) [L.Structure A]
    (x : (Interpretation.id L A).domain) :
    (Interpretation.id L A).quotientEquiv (Quotient.mk (Interpretation.id L A).setoid x) =
      x.val 0 :=
  quotientEquiv_mk (Interpretation.id L A) x

end Interpretation

end TauCeti.ModelTheory
