/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.FixedField
public import TauCeti.FieldTheory.GaloisCohomology.Kummer.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Quotient.RelativeTrace
public import TauCeti.Topology.Algebra.GroupAction.QuotientAddGroup
import TauCeti.Topology.Compactness.InverseSystem
import TauCeti.Topology.InverseSystem

/-!
# Kaletha's profinite group `u`

Let `F` be a field with separable closure `Fˢ` and absolute Galois group `Γ`. For a finite Galois
extension `E / F` inside `Fˢ` and a natural number `n` invertible in `F`, Kaletha's group
`u_{E/F,n} = Res_{E/F} μ_n / μ_n` is the quotient of the restriction of scalars of `μ_n` by the
diagonal `μ_n`. For `F ⊆ E ⊆ E'` and `n ∣ n'` there is a transition map
`u_{E'/F,n'} → u_{E/F,n}`, the norm followed by the `n' / n`-th power, and

```text
u = lim u_{E/F,n}
```

is a commutative profinite group with a continuous action of `Γ`. For a local field of
characteristic zero it is the group by which Kaletha extends `Γ` to define rigid inner forms.

The groups are given here through their points in `Fˢ`, which determine them since they are finite
and étale. As a `Γ`-module `(Res_{E/F} μ_n)(Fˢ)` is the module of functions `Γ ⧸ Γ_E → μ_n(Fˢ)`,
that is `Coind_{Γ_E}^Γ μ_n`, a function `h` on `Γ ⧸ Γ_E` corresponding to `g ↦ g • h(g⁻¹)`. The
constant functions are the image of the unit `μ_n → Coind_{Γ_E}^Γ μ_n`. So `u_{E/F,n}` is
`TauCeti.ContCohomology.CoindQuotient` and the transition maps are
`TauCeti.ContCohomology.CoindQuotient.relativeTrace`. All groups are written additively.

Kaletha takes `F` of characteristic zero, where every `n ≥ 1` is allowed. In general the levels
range over the `n` invertible in `F`, so that `μ_n` is étale and determined by its points in `Fˢ`.

## Main definitions

* `TauCeti.KalethaGroup.Index`: the pairs `(E, n)`, ordered by inclusion and divisibility.
* `TauCeti.KalethaGroup.Level`: the finite `Γ`-module `u_{E/F,n}`, an abbreviation for a
  `TauCeti.ContCohomology.CoindQuotient`, with the classes `TauCeti.KalethaGroup.Level.single`
  of the coinduced functions supported on one coset.
* `TauCeti.KalethaGroup.transition`: the transition maps.
* `TauCeti.KalethaGroup`: the profinite `Γ`-module `u`, as the group of compatible families.
* `TauCeti.KalethaGroup.proj`: the projections `u → u_{E/F,n}`, and `TauCeti.KalethaGroup.lift`:
  the homomorphism to `u` given by a compatible family of homomorphisms to the levels.

## Main results

* `TauCeti.KalethaGroup.transition_surjective`, `TauCeti.KalethaGroup.proj_surjective`: the
  transition maps and the projections are surjective.
* `TauCeti.KalethaGroup.hasBasis_nhds_zero`: the kernels of the projections are a basis of
  neighbourhoods of zero.
* `TauCeti.KalethaGroup.instIsAddTorsionFree`: `u` is torsion-free.
* `TauCeti.KalethaGroup.instSubsingleton`: `u` is trivial over a separably closed field. Without
  the quotient by the diagonal `μ_n` the limit would be the Tate module `lim μ_n`.

## References

* T. Kaletha, *Rigid inner forms of real and p-adic groups*, §3.1, in particular (3.2).
-/

public section

noncomputable section

namespace TauCeti

open ContCohomology

variable (F : Type*) [Field F]

namespace KalethaGroup

/-- The index set of the inverse system defining Kaletha's group `u`: a finite Galois extension
`E / F` inside the separable closure and a natural number `n` invertible in `F`. -/
@[ext]
structure Index where
  /-- The finite Galois extension `E / F`. -/
  field : FiniteGaloisIntermediateField F (SeparableClosure F)
  /-- The exponent `n`. -/
  exponent : ℕ
  /-- The exponent is invertible in `F`; in characteristic zero this is `n ≠ 0`. -/
  natCast_exponent_ne_zero : (exponent : F) ≠ 0

variable {F}

namespace Index

/-- `(E, n) ≤ (E', n')` when `E ⊆ E'` and `n ∣ n'`. -/
instance : PartialOrder (Index F) where
  le i j := i.field ≤ j.field ∧ i.exponent ∣ j.exponent
  le_refl _ := ⟨le_rfl, dvd_rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
  le_antisymm _ _ h h' := Index.ext (h.1.antisymm h'.1) (Nat.dvd_antisymm h.2 h'.2)

theorem le_def {i j : Index F} : i ≤ j ↔ i.field ≤ j.field ∧ i.exponent ∣ j.exponent := Iff.rfl

/-- The pair `(F, 1)` is an index. -/
instance : Nonempty (Index F) := ⟨⟨⊥, 1, by simp⟩⟩

/-- Two pairs are dominated by the compositum of the fields and the product of the exponents. -/
instance : IsDirectedOrder (Index F) where
  directed i j := ⟨⟨i.field ⊔ j.field, i.exponent * j.exponent, by
    rw [Nat.cast_mul]; exact mul_ne_zero i.natCast_exponent_ne_zero j.natCast_exponent_ne_zero⟩,
    ⟨le_sup_left, dvd_mul_right _ _⟩, ⟨le_sup_right, dvd_mul_left _ _⟩⟩

instance (i : Index F) : NeZero i.exponent :=
  ⟨fun h => i.natCast_exponent_ne_zero (by rw [h, Nat.cast_zero])⟩

/-- The subgroup of the absolute Galois group fixing `E`. -/
abbrev subgroup (i : Index F) : Subgroup (AbsoluteGaloisGroup F) :=
  i.field.toIntermediateField.fixingSubgroup

theorem isOpen_subgroup (i : Index F) : IsOpen (i.subgroup : Set (AbsoluteGaloisGroup F)) :=
  i.field.toIntermediateField.fixingSubgroup_isOpen

theorem subgroup_le {i j : Index F} (h : i ≤ j) : j.subgroup ≤ i.subgroup :=
  IntermediateField.fixingSubgroup_le h.1

end Index

/-- **The finite level `u_{E/F,n} = Res_{E/F} μ_n / μ_n`** of Kaletha's group, through its points in
the separable closure: the quotient `Coind_{Γ_E}^Γ μ_n ⧸ μ_n`, a finite discrete `Γ`-module. -/
abbrev Level (i : Index F) : Type _ :=
  CoindQuotient (AbsoluteGaloisGroup F) i.subgroup (KummerCoeff F i.exponent)

namespace Level

variable (i : Index F)

instance : Finite (Level i) :=
  have : Finite (KummerCoeff F i.exponent) :=
    inferInstanceAs (Finite (Additive (rootsOfUnity i.exponent (SeparableClosure F))))
  inferInstanceAs (Finite (CoindQuotient _ i.subgroup (KummerCoeff F i.exponent)))

/-- The class in `u_{E/F,n}` of the coinduced function supported on `Γ_E * g` with value `ζ`
at `g`. -/
def single (g : AbsoluteGaloisGroup F) : KummerCoeff F i.exponent →+ Level i :=
  (CoindQuotient.mk _ _ _).comp (DiscreteCoind.single _ _ _ i.isOpen_subgroup g)

variable {i}

/-- `Level.single` is the class of `DiscreteCoind.single`. -/
theorem single_apply (g : AbsoluteGaloisGroup F) (ζ : KummerCoeff F i.exponent) :
    single i g ζ = CoindQuotient.mk _ _ _ (DiscreteCoind.single _ _ _ i.isOpen_subgroup g ζ) :=
  (rfl)

@[simp]
theorem smul_single (σ g : AbsoluteGaloisGroup F) (ζ : KummerCoeff F i.exponent) :
    σ • single i g ζ = single i (g * σ⁻¹) ζ := by
  rw [single_apply, ← CoindQuotient.mk_smul, DiscreteCoind.smul_single, single_apply]

/-- Moving the base point along `Γ_E` twists the value. -/
@[simp]
theorem single_mul (u : i.subgroup) (g : AbsoluteGaloisGroup F) (ζ : KummerCoeff F i.exponent) :
    single i ((u : AbsoluteGaloisGroup F) * g) ζ = single i g (u⁻¹ • ζ) := by
  rw [single_apply, DiscreteCoind.single_mul, single_apply]

end Level

/-- **The transition map `u_{E'/F,n'} → u_{E/F,n}`** of Kaletha, (3.2), for `E ⊆ E'` and `n ∣ n'`:
the norm of `E' / E` followed by the `n' / n`-th power. -/
def transition {i j : Index F} (h : i ≤ j) : Level j →+[AbsoluteGaloisGroup F] Level i :=
  CoindQuotient.relativeTrace (kummerCoeffPow F h.2)

/-- The transition map is by definition the trace between cokernels of units. -/
theorem transition_eq_relativeTrace {i j : Index F} (h : i ≤ j) :
    transition h = CoindQuotient.relativeTrace (kummerCoeffPow F h.2) := (rfl)

/-- The transition map sends the class of the coinduced function supported on `Γ_{E'} * g` with
value `ζ` at `g` to the class of the one supported on `Γ_E * g` with value `ζ ^ (n' / n)`. -/
@[simp]
theorem transition_single {i j : Index F} (h : i ≤ j) (g : AbsoluteGaloisGroup F)
    (ζ : KummerCoeff F j.exponent) :
    transition h (Level.single j g ζ) = Level.single i g (kummerCoeffPow F h.2 ζ) :=
  CoindQuotient.relativeTrace_mk_single (Index.subgroup_le h) _ j.isOpen_subgroup g ζ

/-- The transition maps are surjective. -/
theorem transition_surjective {i j : Index F} (h : i ≤ j) :
    Function.Surjective (transition h) :=
  CoindQuotient.relativeTrace_surjective j.isOpen_subgroup (Index.subgroup_le h)
    (kummerCoeffPow_surjective h.2)

/-- The transition map from a level to itself is the identity. -/
@[simp]
theorem transition_self (i : Index F) (x : Level i) : transition (le_refl i) x = x := by
  have h : kummerCoeffPow F (dvd_refl i.exponent) = DistribMulActionHom.id _ :=
    DistribMulActionHom.ext kummerCoeffPow_self
  exact (congrArg (fun φ => CoindQuotient.relativeTrace φ x) h).trans
    (CoindQuotient.relativeTrace_id x)

/-- The transition maps compose. -/
@[simp]
theorem transition_transition {i j k : Index F} (hij : i ≤ j) (hjk : j ≤ k) (x : Level k) :
    transition hij (transition hjk x) = transition (hij.trans hjk) x := by
  have h : (kummerCoeffPow F hij.2).comp (kummerCoeffPow F hjk.2) =
      kummerCoeffPow F (hij.trans hjk).2 :=
    DistribMulActionHom.ext (kummerCoeffPow_kummerCoeffPow hij.2 hjk.2)
  exact (CoindQuotient.relativeTrace_relativeTrace (Index.subgroup_le hjk) (Index.subgroup_le hij)
    _ _ x).trans (congrArg (fun φ => CoindQuotient.relativeTrace φ x) h)

/-- The levels and the transition maps are an inverse system. -/
instance : InverseSystem (F := Level (F := F)) (fun _ _ h => transition h) where
  map_self := transition_self
  map_map _ _ _ := transition_transition

-- Here and below `F` is given where a transition map or a projection is applied: otherwise the
-- coercion to a function is searched for before `F` is known, which is slow.
variable (F) in
/-- The compatible families in the product of the levels. -/
private def compatibleFamilies : AddSubgroup (∀ i : Index F, Level i) where
  carrier := {x | ∀ ⦃i j⦄ (h : i ≤ j), transition (F := F) h (x j) = x i}
  zero_mem' _ _ h := map_zero (transition h)
  add_mem' hx hy _ _ h := (map_add (transition h) _ _).trans (congrArg₂ _ (hx h) (hy h))
  neg_mem' hx _ _ h := (map_neg (transition h) _).trans (congrArg _ (hx h))

private theorem mem_compatibleFamilies {x : ∀ i : Index F, Level i} :
    x ∈ compatibleFamilies F ↔ ∀ ⦃i j⦄ (h : i ≤ j), transition (F := F) h (x j) = x i := Iff.rfl

private theorem smul_mem_compatibleFamilies (g : AbsoluteGaloisGroup F) (x : ∀ i : Index F, Level i)
    (hx : x ∈ compatibleFamilies F) : g • x ∈ compatibleFamilies F := fun _ _ h =>
  (map_smul (transition h) g _).trans (congrArg (g • ·) (hx h))

private theorem isClosed_compatibleFamilies :
    IsClosed (compatibleFamilies F : Set (∀ i : Index F, Level i)) :=
  isClosed_setOf_forall_map_eq fun _ _ h => continuous_of_discreteTopology (f := transition h)

end KalethaGroup

/-- **Kaletha's group `u = lim u_{E/F,n}`** over the finite Galois extensions `E / F` inside the
separable closure and the natural numbers `n` invertible in `F`: the compatible families in the
product of the finite levels, with the subspace topology. It is written additively. -/
def KalethaGroup : Type _ := KalethaGroup.compatibleFamilies F

namespace KalethaGroup

@[no_expose] instance : AddCommGroup (KalethaGroup F) :=
  inferInstanceAs (AddCommGroup (compatibleFamilies F))

@[no_expose] instance : TopologicalSpace (KalethaGroup F) :=
  inferInstanceAs (TopologicalSpace (compatibleFamilies F))

instance : IsTopologicalAddGroup (KalethaGroup F) :=
  inferInstanceAs (IsTopologicalAddGroup (compatibleFamilies F))

instance : T2Space (KalethaGroup F) := inferInstanceAs (T2Space (compatibleFamilies F))

instance : TotallyDisconnectedSpace (KalethaGroup F) :=
  inferInstanceAs (TotallyDisconnectedSpace (compatibleFamilies F))

instance : CompactSpace (KalethaGroup F) :=
  isCompact_iff_compactSpace.1 (isClosed_compatibleFamilies (F := F)).isCompact

/-- The absolute Galois group acts on compatible families levelwise. -/
@[no_expose] instance : DistribMulAction (AbsoluteGaloisGroup F) (KalethaGroup F) :=
  (compatibleFamilies F).restrictDistribMulAction smul_mem_compatibleFamilies

instance : ContinuousSMul (AbsoluteGaloisGroup F) (KalethaGroup F) :=
  (compatibleFamilies F).restrictDistribMulAction_continuousSMul smul_mem_compatibleFamilies

variable {F}

/-- The projection `u → u_{E/F,n}`. -/
def proj (i : Index F) : KalethaGroup F →+[AbsoluteGaloisGroup F] Level i where
  toFun x := x.val i
  map_zero' := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The element of `u` given by a compatible family. -/
def mk (x : ∀ i : Index F, Level i) (hx : ∀ ⦃i j⦄ (h : i ≤ j), transition (F := F) h (x j) = x i) :
    KalethaGroup F := ⟨x, hx⟩

@[simp]
theorem proj_mk (x : ∀ i : Index F, Level i) (hx) (i : Index F) : proj i (mk x hx) = x i := (rfl)

@[ext]
theorem ext {x y : KalethaGroup F} (h : ∀ i, proj (F := F) i x = proj (F := F) i y) : x = y :=
  Subtype.ext (funext h)

/-- The projections are compatible with the transition maps. -/
@[simp]
theorem transition_proj {i j : Index F} (h : i ≤ j) (x : KalethaGroup F) :
    transition h (proj j x) = proj i x := x.property h

@[fun_prop]
theorem continuous_proj (i : Index F) : Continuous (proj i) :=
  (continuous_apply i).comp continuous_subtypeVal

variable (F) in
/-- The projections embed `u`, as a topological space, into the product of the levels. -/
theorem isEmbedding_pi_proj :
    Topology.IsEmbedding fun (x : KalethaGroup F) (i : Index F) => proj i x :=
  Topology.IsEmbedding.subtypeVal

/-- A map into `u` is continuous as soon as its projections are. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → KalethaGroup F} :
    Continuous f ↔ ∀ i, Continuous fun x => proj (F := F) i (f x) :=
  (isEmbedding_pi_proj F).isInducing.continuous_iff.trans continuous_pi_iff

section Lift

variable {A : Type*} [AddMonoid A] [DistribMulAction (AbsoluteGaloisGroup F) A]

/-- **The universal property of `u`**: a compatible family of equivariant homomorphisms to the
levels is an equivariant homomorphism to `u`. -/
def lift (f : ∀ i : Index F, A →+[AbsoluteGaloisGroup F] Level i)
    (hf : ∀ ⦃i j⦄ (h : i ≤ j) (a : A), transition (F := F) h (f j a) = f i a) :
    A →+[AbsoluteGaloisGroup F] KalethaGroup F where
  toFun a := mk (fun i => f i a) fun _ _ h => hf h a
  map_zero' := ext fun i => map_zero (f i)
  map_add' a b := ext fun i => map_add (f i) a b
  map_smul' σ a := ext fun i => map_smul (f i) σ a

@[simp]
theorem proj_lift (f : ∀ i : Index F, A →+[AbsoluteGaloisGroup F] Level i)
    (hf : ∀ ⦃i j⦄ (h : i ≤ j) (a : A), transition (F := F) h (f j a) = f i a) (i : Index F)
    (a : A) : proj i (lift f hf a) = f i a := (rfl)

/-- Equivariant homomorphisms to `u` are determined by their projections. -/
theorem hom_ext {f g : A →+[AbsoluteGaloisGroup F] KalethaGroup F}
    (h : ∀ i, (proj i).comp f = (proj i).comp g) : f = g :=
  DistribMulActionHom.ext fun a => ext fun i => DFunLike.congr_fun (h i) a

theorem continuous_lift [TopologicalSpace A]
    {f : ∀ i : Index F, A →+[AbsoluteGaloisGroup F] Level i}
    (hf : ∀ ⦃i j⦄ (h : i ≤ j) (a : A), transition (F := F) h (f j a) = f i a)
    (hc : ∀ i, Continuous (f i)) : Continuous (lift f hf) :=
  continuous_iff.2 hc

end Lift

/-- **The projections `u → u_{E/F,n}` are surjective.** -/
theorem proj_surjective (i : Index F) : Function.Surjective (proj i) := fun y => by
  obtain ⟨x, hx, hxy⟩ := exists_forall_map_eq_and_eq_of_surjective
    (fun _ _ h => transition (F := F) h) (fun _ _ h => transition_surjective h) y
  exact ⟨mk x hx, (proj_mk x hx i).trans hxy⟩

/-- **The kernels of the projections to the finite levels are a basis of neighbourhoods of zero**
in `u`. -/
theorem hasBasis_nhds_zero :
    (nhds (0 : KalethaGroup F)).HasBasis (fun _ : Index F => True) fun i => {x | proj i x = 0} := by
  simpa only [map_zero] using (isEmbedding_pi_proj F).isInducing.hasBasis_nhds_of_forall_map_eq
    (f := fun _ _ h => transition (F := F) h) (fun _ _ h x => transition_proj h x) 0

/-- The exponent `n` kills the finite level `u_{E/F,n}`. -/
theorem Level.exponent_nsmul_eq_zero {i : Index F} (x : Level i) : i.exponent • x = 0 := by
  obtain ⟨f, rfl⟩ := CoindQuotient.mk_surjective x
  have hf : i.exponent • f = 0 := DiscreteCoind.ext fun g => nsmul_kummerCoeff_eq_zero (f g)
  rw [← map_nsmul, hf, map_zero]

/-- `u` has no `m`-torsion for `m` invertible in `F`: if `f : Γ ⧸ Γ_E → μ_{mn}` has constant `m`-th
power, then the `m`-th power map to level `n` sends it to a constant. -/
private theorem eq_zero_of_nsmul_eq_zero {m : ℕ} (hm : (m : F) ≠ 0) {x : KalethaGroup F}
    (h : m • x = 0) : x = 0 := by
  refine ext fun i => ?_
  -- the index `(E, m * n)` over `i = (E, n)`
  have hj : ((m * i.exponent : ℕ) : F) ≠ 0 := by
    rw [Nat.cast_mul]
    exact mul_ne_zero hm i.natCast_exponent_ne_zero
  have hij : i ≤ ⟨i.field, m * i.exponent, hj⟩ := ⟨le_rfl, dvd_mul_left _ _⟩
  rw [map_zero, ← transition_proj hij]
  obtain ⟨f, hf⟩ := CoindQuotient.mk_surjective (proj (F := F) ⟨i.field, m * i.exponent, hj⟩ x)
  have hmf : CoindQuotient.mk _ _ _ (m • f) = 0 := by
    rw [map_nsmul, hf, ← map_nsmul, h, map_zero]
  obtain ⟨ζ, hζ⟩ := CoindQuotient.mk_eq_zero_iff.1 hmf
  have hζ' (g : AbsoluteGaloisGroup F) : g • ζ = m • f g :=
    (DiscreteCoind.unit_apply ζ g).symm.trans (DFunLike.congr_fun hζ g)
  have h1 : ζ = m • f 1 := by rw [← hζ' 1, one_smul]
  rw [← hf, transition_eq_relativeTrace, CoindQuotient.relativeTrace_mk,
    DiscreteCoind.relativeTrace_self, CoindQuotient.mk_eq_zero_iff]
  refine ⟨kummerCoeffPow F hij.2 (f 1), DiscreteCoind.ext fun g => ?_⟩
  have hn : m * i.exponent / i.exponent = m :=
    Nat.mul_div_cancel _ (Nat.pos_of_neZero i.exponent)
  -- the power map only depends on the `m`-th multiple, and the `m`-th multiples agree
  refine (DiscreteCoind.unit_apply _ g).trans <|
    Eq.trans ?_ (DiscreteCoind.mapHom_apply _ _ f g).symm
  refine (map_smul (kummerCoeffPow F hij.2) g (f 1)).symm.trans <|
    Additive.toMul.injective <| Subtype.ext ?_
  rw [DistribMulActionHom.coe_fn_coe, coe_toMul_kummerCoeffPow, coe_toMul_kummerCoeffPow, hn,
    ← SubmonoidClass.coe_pow, ← SubmonoidClass.coe_pow, ← toMul_nsmul, ← toMul_nsmul, ← hζ' g, h1,
    smul_comm]

/-- **Kaletha's group `u` is torsion-free**, although it is a limit of finite groups. If `F` has
characteristic `p > 0`, multiplication by `p` is injective because the levels have exponent prime
to `p`. -/
instance instIsAddTorsionFree : IsAddTorsionFree (KalethaGroup F) where
  eq_of_nsmul_eq_nsmul_of_addCommute m hm x y _ hxy := by
    obtain ⟨p, hp⟩ := CharP.exists F
    have key : ∀ z : KalethaGroup F, m • z = 0 → z = 0 := fun z hz => by
      obtain rfl | hp0 := eq_or_ne p 0
      · have := CharP.charP_to_charZero F
        exact eq_zero_of_nsmul_eq_zero (Nat.cast_ne_zero.2 hm) hz
      have hpp : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right hp0
      obtain ⟨e, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hpp.ne_one
      refine eq_zero_of_nsmul_eq_zero (mt (CharP.cast_eq_zero_iff F p m').1 hm') (ext fun i => ?_)
      -- at level `(E, n)` both `p ^ e` and `n` kill the image of `m' • z`
      have hcop : (p ^ e).Coprime i.exponent := .pow_left e <| hpp.coprime_iff_not_dvd.2 <|
        mt (CharP.cast_eq_zero_iff F p _).2 i.natCast_exponent_ne_zero
      have h1 : p ^ e • proj (F := F) i (m' • z) = 0 := by
        rw [← map_nsmul, ← mul_nsmul', hz, map_zero]
      rw [map_zero]
      exact (nsmul_eq_zero_iff_of_coprime hcop).1 ⟨h1, Level.exponent_nsmul_eq_zero _⟩
    exact sub_eq_zero.1 (key _ (by rw [nsmul_sub, hxy, sub_self]))

/-- The level `u_{F/F,n} = μ_n / μ_n` is trivial. -/
theorem subsingleton_level_of_field_eq_bot {i : Index F} (hi : i.field = ⊥) :
    Subsingleton (Level i) := by
  have h : i.subgroup = ⊤ := by
    rw [Index.subgroup, hi]
    exact IntermediateField.fixingSubgroup_bot
  rw [Level, h]
  infer_instance

/-- **`u` is trivial over a separably closed field**, where the only finite Galois extension is `F`
itself. -/
instance instSubsingleton [IsSepClosed F] : Subsingleton (KalethaGroup F) :=
  have (i : Index F) : Subsingleton (Level i) :=
    subsingleton_level_of_field_eq_bot <| FiniteGaloisIntermediateField.val_injective <|
      IntermediateField.eq_bot_of_isSepClosed_of_isSeparable _
  ⟨fun _ _ => ext fun _ => Subsingleton.elim _ _⟩

end KalethaGroup

end TauCeti
