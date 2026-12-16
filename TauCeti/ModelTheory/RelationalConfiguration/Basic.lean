/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.LanguageMap
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.SetTheory.Cardinal.Continuum
public import TauCeti.Algebra.GroupAction.FiniteSupportPerm
import Mathlib.MeasureTheory.Constructions.Cylinders

/-!
# Relational configurations

A **relational configuration** on a vertex type `V` interprets the relational part of a
one-sorted first-order language `L`: it is a truth value for every atom `R(v₁, …, vₙ)`, an `n`-ary
relation symbol of `L` together with an `n`-tuple of vertices. Tuple entries may repeat, so a
configuration also records the value of `R(v, v)` and the like; nothing here assumes distinct
coordinates.

Configurations carry the product σ-algebra, with one Boolean coordinate per atom. Pulling a
configuration back along a map of vertex types `f : V → W` reads each atom of `V` at its image
atom of `W`. This **restriction** is measurable and functorial: restriction along the identity is
the identity, and restriction along a composite is the composite of the restrictions in the
opposite order.

Functoriality makes restriction along inverses a left action of the permutations of `V` by
relabelling vertices, and each permutation acts measurably. Over the vertex set `ℕ`, the
finitely supported permutations `TauCeti.FinitaryPerm` act in the same way; this is the action
under which laws of random structures on `ℕ` are invariant or ergodic.

The function symbols of `L` are permitted and play no role. A structure of `L` determines a
configuration by deciding its relations (`ofStructure`).

## Main definitions

* `TauCeti.RelationalConfiguration.Atom L V` — a relation symbol of `L` with a tuple of vertices;
* `TauCeti.RelationalConfiguration L V` — a truth value for every atom;
* `TauCeti.RelationalConfiguration.equivFun` — a configuration is its truth-value function on
  atoms;
* `TauCeti.RelationalConfiguration.restrict` — pulling a configuration back along a vertex map;
* `FirstOrder.Language.LHom.onAtom` — renaming the relation symbol of an atom along a language
  map;
* `TauCeti.RelationalConfiguration.instMulActionPerm` — permutations of `V` relabel configurations
  on `V`;
* `TauCeti.RelationalConfiguration.instMulActionFinitaryPerm` — finitely supported permutations
  of `ℕ` relabel configurations over `ℕ`;
* `TauCeti.RelationalConfiguration.ofStructure` — the configuration of an `L`-structure.

## Main results

* `TauCeti.RelationalConfiguration.measurable_iff` — a map into configurations is measurable
  exactly when each atom coordinate is;
* `TauCeti.RelationalConfiguration.exists_countable_mem_iff_of_measurableSet` — a measurable set
  of configurations is determined by countably many atoms, however many atoms there are;
* `TauCeti.RelationalConfiguration.mk_eq_two_power` — there are `2 ^ #(Atom L V)`
  configurations;
* `TauCeti.RelationalConfiguration.mk_le_continuum` and
  `TauCeti.RelationalConfiguration.mk_eq_continuum` — there are at most continuum many
  configurations on a countable carrier in a countable relational vocabulary, and exactly
  continuum many when the carrier is infinite and some relation symbol has positive arity;
* `TauCeti.RelationalConfiguration.measurable_restrict` — restriction is measurable;
* `TauCeti.RelationalConfiguration.restrict_id` and
  `TauCeti.RelationalConfiguration.restrict_comp` — restriction is functorial;
* `TauCeti.RelationalConfiguration.instMeasurableConstSMulPerm` and
  `TauCeti.RelationalConfiguration.instMeasurableConstSMulFinitaryPerm` — each relabelling is
  measurable.
-/

public section

open MeasureTheory

namespace TauCeti

open _root_.FirstOrder (Language)

/-- An atom of the language `L` over the vertex type `V`: an `n`-ary relation symbol together with
an `n`-tuple of vertices, whose entries may repeat. -/
@[expose] def RelationalConfiguration.Atom (L : Language) (V : Type*) : Type _ :=
  Σ n, L.Relations n × (Fin n → V)

/-- A **relational configuration** of `L` on `V`: a truth value for every atom. -/
@[expose] def RelationalConfiguration (L : Language) (V : Type*) : Type _ :=
  RelationalConfiguration.Atom L V → Bool

namespace RelationalConfiguration

variable {L : Language} {V W X : Type*}

/-! ### Atoms -/

/-- The atom with relation symbol `R` and argument tuple `x`. -/
def atom {n : ℕ} (R : L.Relations n) (x : Fin n → V) : Atom L V := ⟨n, R, x⟩

/-- Two atoms are equal exactly when they have the same relation symbol, together with its arity,
and the same argument tuple. -/
@[simp]
theorem atom_eq_atom_iff {n m : ℕ} {R : L.Relations n} {S : L.Relations m} {x : Fin n → V}
    {y : Fin m → V} :
    atom R x = atom S y ↔ (⟨n, R⟩ : Σ n, L.Relations n) = ⟨m, S⟩ ∧ x ≍ y := by
  constructor
  · intro h
    cases h
    exact ⟨rfl, .rfl⟩
  · rintro ⟨h, hxy⟩
    cases h
    cases hxy
    rfl

/-- Distinct argument tuples give distinct atoms `R(x)`. -/
theorem atom_injective {n : ℕ} (R : L.Relations n) :
    Function.Injective (atom R : (Fin n → V) → Atom L V) := fun _ _ h =>
  eq_of_heq (atom_eq_atom_iff.1 h).2

/-- Distinct elements give distinct unary atoms `R(v)`. -/
theorem atom_unary_injective (R : L.Relations 1) :
    Function.Injective fun v : V => atom R ![v] := fun v w h => by
  simpa using congrFun (atom_injective R h) 0

/-- The relation symbol of an atom, together with its arity. -/
def Atom.symbol (a : Atom L V) : Σ n, L.Relations n := ⟨a.1, a.2.1⟩

@[simp]
theorem Atom.symbol_atom {n : ℕ} (R : L.Relations n) (x : Fin n → V) :
    (atom R x).symbol = ⟨n, R⟩ := (rfl)

/-- Every atom is `atom R x` for its relation symbol and tuple. -/
@[elab_as_elim]
theorem Atom.induction_atom {motive : Atom L V → Prop}
    (h : ∀ {n : ℕ} (R : L.Relations n) (x : Fin n → V), motive (atom R x)) (a : Atom L V) :
    motive a := by
  obtain ⟨n, R, x⟩ := a
  exact h R x

/-- An atom is the atom of its relation symbol and its tuple. -/
@[simp]
theorem Atom.eta (p : Atom L V) : atom p.2.1 p.2.2 = p :=
  (rfl)

/-- Over an empty vertex type, every atom is nullary. -/
theorem Atom.exists_eq_atom_of_isEmpty [IsEmpty V] (a : Atom L V) :
    ∃ R : L.Relations 0, a = atom R Fin.elim0 := by
  obtain ⟨n, R, x⟩ := a
  cases n with
  | zero => exact ⟨R, by rw [Subsingleton.elim x Fin.elim0]; exact (Atom.eta _).symm⟩
  | succ n => exact isEmptyElim (x 0)

/-- In a language whose relation symbols are all unary, every atom is `R(v)` for a unary symbol
`R` and an element `v`. -/
theorem Atom.exists_eq_atom_of_unary [IsEmpty (L.Relations 0)]
    [∀ n, IsEmpty (L.Relations (n + 2))] (a : Atom L V) :
    ∃ (R : L.Relations 1) (v : V), a = atom R ![v] := by
  induction a using Atom.induction_atom with
  | @h n R x =>
    rcases n with _ | _ | n
    · exact isEmptyElim R
    · exact ⟨R, x 0, congrArg (atom R) (funext fun i => by fin_cases i; rfl)⟩
    · exact isEmptyElim R

/-- Relabel the arguments of an atom along a vertex map. -/
def Atom.map (f : V → W) (a : Atom L V) : Atom L W := ⟨a.1, a.2.1, f ∘ a.2.2⟩

@[simp]
theorem Atom.map_atom (f : V → W) {n : ℕ} (R : L.Relations n) (x : Fin n → V) :
    (atom R x).map f = atom R (f ∘ x) := (rfl)

/-- Relabelling a unary atom `R(v)` along `f` gives `R(f v)`. -/
theorem Atom.map_atom_unary (f : V → W) (R : L.Relations 1) (v : V) :
    (atom R ![v]).map f = atom R ![f v] := by
  rw [Atom.map_atom, Matrix.vec_single_eq_const, Matrix.vec_single_eq_const, Function.comp_def]

@[simp]
theorem Atom.map_id (a : Atom L V) : a.map id = a := (rfl)

theorem Atom.map_comp (g : W → X) (f : V → W) (a : Atom L V) :
    a.map (g ∘ f) = (a.map f).map g := (rfl)

/-- Relabelling the arguments of an atom keeps its relation symbol. -/
@[simp]
theorem Atom.symbol_map (f : V → W) (a : Atom L V) : (a.map f).symbol = a.symbol := (rfl)

/-- Rename the relation symbol of an atom along a language map, keeping its arguments. -/
def _root_.FirstOrder.Language.LHom.onAtom {L' : Language} (g : L →ᴸ L') (a : Atom L V) :
    Atom L' V :=
  ⟨a.1, g.onRelation a.2.1, a.2.2⟩

@[simp]
theorem _root_.FirstOrder.Language.LHom.onAtom_atom {L' : Language} (g : L →ᴸ L') {n : ℕ}
    (R : L.Relations n) (x : Fin n → V) : g.onAtom (atom R x) = atom (g.onRelation R) x := (rfl)

/-- Renaming the relation symbol of an atom commutes with relabelling its arguments. -/
theorem _root_.FirstOrder.Language.LHom.onAtom_map {L' : Language} (g : L →ᴸ L') (f : V → W)
    (a : Atom L V) : g.onAtom (a.map f) = (g.onAtom a).map f := (rfl)

@[simp]
theorem _root_.FirstOrder.Language.LHom.id_onAtom (a : Atom L V) :
    (FirstOrder.Language.LHom.id L).onAtom a = a := (rfl)

/-- Renaming the relation symbol of an atom renames its symbol, keeping the arity. -/
@[simp]
theorem _root_.FirstOrder.Language.LHom.symbol_onAtom {L' : Language} (g : L →ᴸ L')
    (a : Atom L V) : (g.onAtom a).symbol = ⟨a.symbol.1, g.onRelation a.symbol.2⟩ := (rfl)

theorem _root_.FirstOrder.Language.LHom.comp_onAtom {L' L'' : Language} (g : L' →ᴸ L'')
    (f : L →ᴸ L') (a : Atom L V) : (g.comp f).onAtom a = g.onAtom (f.onAtom a) := (rfl)

/-- The atoms relabelled from `Fin m` are relabelled from `Fin n` for every `n ≥ m`. -/
private theorem Atom.exists_map_val_of_le {m n : ℕ} (hmn : m ≤ n) {a : Atom L ℕ}
    (ha : ∃ b : Atom L (Fin m), b.map Fin.val = a) : ∃ b : Atom L (Fin n), b.map Fin.val = a := by
  obtain ⟨b, rfl⟩ := ha
  -- `Fin.val ∘ Fin.castLE hmn` is `Fin.val` by definition; no rewrite lemma states it.
  exact ⟨b.map (Fin.castLE hmn), by rw [← Atom.map_comp]; rfl⟩

/-- Every finite set of atoms over `ℕ` has its vertices below some bound `n`, so its atoms are
relabelled from atoms of `Fin n`. -/
theorem Atom.exists_forall_map_val (J : Finset (Atom L ℕ)) :
    ∃ n, ∀ a ∈ J, ∃ b : Atom L (Fin n), b.map Fin.val = a := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a J _ ih =>
    obtain ⟨m, hm⟩ := ih
    -- The single atom `a` has its finitely many vertices below some bound `k`.
    obtain ⟨k, hk⟩ : ∃ k, ∃ b : Atom L (Fin k), b.map Fin.val = a := by
      induction a using Atom.induction_atom with
      | h R x =>
        obtain ⟨k, hk⟩ := Finset.exists_nat_subset_range (Finset.univ.image x)
        exact ⟨k, atom R fun i => ⟨x i, Finset.mem_range.1 (hk (Finset.mem_image_of_mem _
          (Finset.mem_univ i)))⟩, by rw [Atom.map_atom]; rfl⟩
    refine ⟨max k m, fun b hb => ?_⟩
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact exists_map_val_of_le (le_max_left k m) hk
    · exact exists_map_val_of_le (le_max_right k m) (hm b hb)

/-! ### Configurations -/

/-- The value of a configuration at the atom `R(x)`. -/
def eval (c : RelationalConfiguration L V) (a : Atom L V) : Bool := c a

/-- Evaluation reads the underlying Boolean function at an atom. -/
theorem eval_def (c : RelationalConfiguration L V) (a : Atom L V) : c.eval a = c a := (rfl)

/-- Build a configuration from its value at every atom. A bare function on atoms only unfolds to a
configuration, so this gives it the configuration type, with `eval_mk` to rewrite with. -/
def mk (c : Atom L V → Bool) : RelationalConfiguration L V := c

@[simp]
theorem eval_mk (c : Atom L V → Bool) (a : Atom L V) : (mk c).eval a = c a := (rfl)

/-- Configurations are determined by their values at atoms. -/
@[ext]
theorem ext {c d : RelationalConfiguration L V} (h : ∀ a, c.eval a = d.eval a) : c = d :=
  funext h

/-- A configuration is rebuilt from its values at atoms. -/
@[simp]
theorem mk_eval (c : RelationalConfiguration L V) : mk c.eval = c :=
  ext fun a => eval_mk _ a

/-- A configuration is its truth-value function on atoms, through `eval` and `mk`. -/
def equivFun : RelationalConfiguration L V ≃ (Atom L V → Bool) where
  toFun c := c.eval
  invFun := mk
  left_inv := mk_eval
  right_inv f := funext (eval_mk f)

@[simp]
theorem equivFun_apply (c : RelationalConfiguration L V) : equivFun c = c.eval := (rfl)

@[simp]
theorem equivFun_symm_apply (f : Atom L V → Bool) : equivFun.symm f = mk f := (rfl)

/-- A language with countably many relation symbols of each arity has countably many atoms over a
countable vertex type. -/
instance [∀ n, Countable (L.Relations n)] [Countable V] : Countable (Atom L V) :=
  inferInstanceAs (Countable (Σ n, L.Relations n × (Fin n → V)))

/-- On an infinite carrier, a relation symbol of positive arity gives infinitely many atoms. -/
theorem Atom.infinite_of_relations [Infinite V] {n : ℕ} (hn : n ≠ 0) (R : L.Relations n) :
    Infinite (Atom L V) :=
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have : Nonempty (L.Relations n) := ⟨R⟩
  have := Infinite.sigma_of_right (β := fun n => L.Relations n × (Fin n → V)) (a := n)
  inferInstanceAs (Infinite (Σ n, L.Relations n × (Fin n → V)))

/-- A configuration is a truth value for every atom, so there are `2 ^ #(Atom L V)` of them. -/
theorem mk_eq_two_power (L : Language) (V : Type*) :
    Cardinal.mk (RelationalConfiguration L V) = 2 ^ Cardinal.mk (Atom L V) := by
  rw [RelationalConfiguration, Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.lift_ofNat,
    Cardinal.lift_uzero]

/-- There are at most continuum many configurations on a countable carrier in a countable
relational vocabulary. Function symbols play no role. -/
theorem mk_le_continuum (L : Language) (V : Type*)
    [∀ n, Countable (L.Relations n)] [Countable V] :
    Cardinal.mk (RelationalConfiguration L V) ≤ Cardinal.continuum :=
  (mk_eq_two_power L V).trans_le <|
    (Cardinal.power_le_power_left two_ne_zero Cardinal.mk_le_aleph0).trans_eq
      Cardinal.two_power_aleph0

/-- **There are continuum many configurations** on a countably infinite carrier in a language
with countably many relation symbols of each arity, one of them of positive arity. -/
theorem mk_eq_continuum (L : Language) (V : Type*)
    [∀ n, Countable (L.Relations n)] [Countable V] [Infinite V] {n : ℕ} (hn : n ≠ 0)
    (R : L.Relations n) :
    Cardinal.mk (RelationalConfiguration L V) = Cardinal.continuum := by
  have := Atom.infinite_of_relations (V := V) hn R
  rw [mk_eq_two_power, Cardinal.mk_eq_aleph0, Cardinal.two_power_aleph0]

/-- Configurations carry the product σ-algebra, one Boolean coordinate per atom. -/
instance : MeasurableSpace (RelationalConfiguration L V) :=
  inferInstanceAs (MeasurableSpace (Atom L V → Bool))

/-- Reading off one atom is measurable. -/
@[fun_prop]
theorem measurable_eval (a : Atom L V) :
    Measurable fun c : RelationalConfiguration L V => c.eval a :=
  measurable_pi_apply (X := fun _ : Atom L V => Bool) a

/-- Cylinders are measurable even when the language or carrier is uncountable. -/
@[measurability]
theorem measurableSet_setOf_eval (a : Atom L V) (b : Bool) :
    MeasurableSet {c : RelationalConfiguration L V | c.eval a = b} :=
  (measurable_eval a) (measurableSet_singleton b)

/-- Finite cylinders, prescribing the answers to finitely many atoms, are measurable even when the
language or carrier is uncountable. -/
@[measurability]
theorem measurableSet_setOf_forall_eval (s : Finset (Atom L V)) (f : Atom L V → Bool) :
    MeasurableSet {c : RelationalConfiguration L V | ∀ a ∈ s, c.eval a = f a} := by
  simp only [Set.ofPred_forall]
  exact .biInter s.countable_toSet fun a _ => measurableSet_setOf_eval a (f a)

/-- Building a configuration from its values at atoms is measurable. -/
@[fun_prop]
theorem measurable_mk : Measurable (mk : (Atom L V → Bool) → RelationalConfiguration L V) :=
  measurable_id

/-- A map into configurations is measurable exactly when each atom coordinate is. -/
theorem measurable_iff {Ω : Type*} [MeasurableSpace Ω] {F : Ω → RelationalConfiguration L V} :
    Measurable F ↔ ∀ a, Measurable fun ω => (F ω).eval a :=
  measurable_pi_iff (X := fun _ : Atom L V => Bool)

/-- **Measurable sets depend on countably many atoms.** Membership in a measurable set of
configurations is decided by the values at some countable set of atoms, even when there are
uncountably many atoms. -/
theorem exists_countable_mem_iff_of_measurableSet {S : Set (RelationalConfiguration L V)}
    (hS : MeasurableSet S) :
    ∃ I : Set (Atom L V), I.Countable ∧
      ∀ ⦃c d : RelationalConfiguration L V⦄, Set.EqOn c.eval d.eval I → (c ∈ S ↔ d ∈ S) := by
  obtain ⟨I, t, hI, hSt⟩ := (hS.preimage measurable_mk).eq_preimage_restrict_countable
  have hmem (c : RelationalConfiguration L V) : c ∈ S ↔ I.domRestrict c.eval ∈ t := by
    simpa only [Set.mem_preimage, mk_eval] using Set.ext_iff.1 hSt c.eval
  refine ⟨I, hI, fun c d hcd => ?_⟩
  rw [hmem, hmem,
    show I.domRestrict c.eval = I.domRestrict d.eval from funext fun a => hcd a.property]

/-! ### Restriction -/

/-- Pull a configuration back along a vertex map: the atom `R(x)` of `V` takes the value of the
atom `R(f ∘ x)` of `W`. -/
def restrict (f : V → W) (c : RelationalConfiguration L W) : RelationalConfiguration L V :=
  mk fun a => c.eval (a.map f)

@[simp]
theorem eval_restrict (f : V → W) (c : RelationalConfiguration L W) (a : Atom L V) :
    (c.restrict f).eval a = c.eval (a.map f) := (rfl)

@[simp]
theorem restrict_id (c : RelationalConfiguration L V) : c.restrict id = c := (rfl)

/-- Restriction along a composite is the composite of the restrictions, in the opposite order. -/
theorem restrict_comp (g : W → X) (f : V → W) (c : RelationalConfiguration L X) :
    c.restrict (g ∘ f) = (c.restrict g).restrict f := (rfl)

/-- Restriction is measurable: each atom coordinate of the restriction is an atom coordinate of
the source. -/
@[fun_prop]
theorem measurable_restrict (f : V → W) :
    Measurable (restrict (L := L) f) :=
  measurable_iff.2 fun a => by simpa using measurable_eval (a.map f)

/-! ### Extension by `false` -/

/-- Relabelling atoms along an injective vertex map is injective. -/
theorem Atom.map_injective {f : V → W} (hf : Function.Injective f) :
    Function.Injective (Atom.map (L := L) f) := by
  rintro ⟨n, R, x⟩ ⟨m, S, y⟩ h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  obtain ⟨rfl, h⟩ := Prod.mk.inj (eq_of_heq h)
  cases hf.comp_left h
  rfl

/-- Extend a configuration along a vertex map `f : V → W`: an atom of `W` relabelled from an atom
of `V` takes the value of such an atom, and every other atom is false. Along an injective map the
relabelled atom is unique (`eval_extend_map`), so restriction undoes extension
(`restrict_extend`). -/
noncomputable def extend (f : V → W) (c : RelationalConfiguration L V) :
    RelationalConfiguration L W :=
  mk (Function.extend (Atom.map f) c.eval fun _ => false)

/-- The value of an extension at an atom, through `Function.extend`. -/
theorem eval_extend (f : V → W) (c : RelationalConfiguration L V) (a : Atom L W) :
    (c.extend f).eval a = Function.extend (Atom.map f) c.eval (fun _ => false) a := (rfl)

/-- Along an injective map, the relabelled atom `R(f ∘ x)` of the extension takes the value of the
atom `R(x)`. -/
@[simp]
theorem eval_extend_map {f : V → W} (hf : Function.Injective f) (c : RelationalConfiguration L V)
    (a : Atom L V) : (c.extend f).eval (a.map f) = c.eval a := by
  rw [eval_extend, (Atom.map_injective hf).extend_apply]

/-- An atom of `W` that is not relabelled from an atom of `V` is false in the extension. -/
theorem eval_extend_of_forall_ne {f : V → W} (c : RelationalConfiguration L V) {a : Atom L W}
    (ha : ∀ b : Atom L V, b.map f ≠ a) : (c.extend f).eval a = false := by
  rw [eval_extend, Function.extend_apply' _ _ a fun ⟨b, hb⟩ => ha b hb]

/-- Along an injective map, restriction undoes extension. -/
@[simp]
theorem restrict_extend {f : V → W} (hf : Function.Injective f)
    (c : RelationalConfiguration L V) : (c.extend f).restrict f = c :=
  ext fun a => by rw [eval_restrict, eval_extend_map hf]

/-- Extension is measurable: each atom coordinate of the extension is an atom coordinate of the
source or constantly false. -/
@[fun_prop]
theorem measurable_extend (f : V → W) : Measurable (extend (L := L) f) := by
  refine measurable_iff.2 fun a => ?_
  classical
  by_cases ha : ∃ b : Atom L V, b.map f = a
  · simpa only [eval_extend, Function.extend_def, ha, ↓reduceDIte] using measurable_eval _
  · simpa only [eval_extend, Function.extend_def, ha, ↓reduceDIte] using measurable_const

/-! ### Configurations of structures -/

open Classical in
/-- The configuration of an `L`-structure: an atom holds exactly when its relation does. -/
noncomputable def ofStructure (L : Language) (V : Type*) [L.Structure V] :
    RelationalConfiguration L V :=
  mk fun a => decide (Language.Structure.RelMap a.2.1 a.2.2)

open Classical in
@[simp]
theorem eval_ofStructure [L.Structure V] {n : ℕ} (R : L.Relations n) (x : Fin n → V) :
    (ofStructure L V).eval (atom R x) = decide (Language.Structure.RelMap R x) := (rfl)

/-! ### Relabelling by permutations -/

/-- Permutations of `V` relabel configurations on `V`: `σ` acts by restriction along `σ⁻¹`, so
that relabelling is a left action. -/
instance instSMulPerm : SMul (Equiv.Perm V) (RelationalConfiguration L V) :=
  ⟨fun σ c => c.restrict ⇑σ⁻¹⟩

/-- Relabelling by `σ` is restriction along `σ⁻¹`. -/
theorem perm_smul_def (σ : Equiv.Perm V) (c : RelationalConfiguration L V) :
    σ • c = c.restrict ⇑σ⁻¹ := (rfl)

/-- Relabelling by `σ` reads every atom at its relabelling along `σ⁻¹`. -/
@[simp]
theorem eval_perm_smul (σ : Equiv.Perm V) (c : RelationalConfiguration L V) (a : Atom L V) :
    (σ • c).eval a = c.eval (a.map σ.symm) := by
  rw [perm_smul_def, eval_restrict, Equiv.Perm.coe_inv]

/-- Relabelling by `σ` reads the atom `R (σ ∘ v)` as the original configuration reads `R v`. -/
theorem eval_perm_smul_atom_comp (σ : Equiv.Perm V) (c : RelationalConfiguration L V) {n : ℕ}
    (R : L.Relations n) (v : Fin n → V) : (σ • c).eval (atom R (σ ∘ v)) = c.eval (atom R v) := by
  simp [Function.comp_def]

/-- Relabelling by permutations is a left action on configurations. -/
instance instMulActionPerm : MulAction (Equiv.Perm V) (RelationalConfiguration L V) where
  one_smul c := by rw [perm_smul_def, inv_one, Equiv.Perm.coe_one, restrict_id]
  mul_smul σ τ c := by
    rw [perm_smul_def, perm_smul_def, perm_smul_def, mul_inv_rev, Equiv.Perm.coe_mul,
      restrict_comp]

/-- Each relabelling by a permutation is measurable. -/
instance instMeasurableConstSMulPerm :
    MeasurableConstSMul (Equiv.Perm V) (RelationalConfiguration L V) :=
  ⟨fun _ => measurable_restrict _⟩

/-! ### Finitary relabelling of configurations over `ℕ` -/

/-- Finitely supported permutations of `ℕ` relabel configurations over `ℕ`: `g` acts by
restriction along `g⁻¹`, so that relabelling is a left action. -/
instance instSMulFinitaryPerm : SMul FinitaryPerm (RelationalConfiguration L ℕ) :=
  ⟨fun g c => c.restrict ⇑(FinitaryPerm.toPerm g)⁻¹⟩

/-- Relabelling by `g` is restriction along `g⁻¹`. -/
theorem finitaryPerm_smul_def (g : FinitaryPerm) (c : RelationalConfiguration L ℕ) :
    g • c = c.restrict ⇑(FinitaryPerm.toPerm g)⁻¹ := (rfl)

/-- Relabelling by `g` reads every atom at its relabelling along `g⁻¹`. -/
@[simp]
theorem eval_finitaryPerm_smul (g : FinitaryPerm) (c : RelationalConfiguration L ℕ)
    (a : Atom L ℕ) : (g • c).eval a = c.eval (a.map ⇑(FinitaryPerm.toPerm g)⁻¹) := by
  rw [finitaryPerm_smul_def, eval_restrict]

/-- Finitary relabelling by `g` is relabelling by the underlying permutation of `ℕ`. -/
theorem finitaryPerm_smul_eq_toPerm_smul (g : FinitaryPerm) (c : RelationalConfiguration L ℕ) :
    g • c = FinitaryPerm.toPerm g • c := (rfl)

/-- Finitary relabelling is a left action on configurations over `ℕ`. -/
instance instMulActionFinitaryPerm : MulAction FinitaryPerm (RelationalConfiguration L ℕ) where
  one_smul c := ext fun a => by simp [FinitaryPerm.toPerm_one, Atom.map_id]
  mul_smul g h c := ext fun a => by simp [FinitaryPerm.toPerm_mul, mul_inv_rev, ← Atom.map_comp]

/-- Each finitary relabelling of configurations over `ℕ` is measurable. -/
instance instMeasurableConstSMulFinitaryPerm :
    MeasurableConstSMul FinitaryPerm (RelationalConfiguration L ℕ) :=
  ⟨fun _ => measurable_restrict _⟩

end RelationalConfiguration

end TauCeti
