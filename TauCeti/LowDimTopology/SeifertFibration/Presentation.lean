/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The oriented Seifert presentation

We encode the ordered presentation in Peter Orlik, *Seifert Manifolds*,
Lecture Notes in Mathematics 291 (1972), §5.3, pp. 90–91, for type o₁.
The presentation is defined for integral coefficients, including signed and zero multiplicities.
The comparison with Orlik's closed Seifert bundles uses his positive normalized invariants.

This file advances the algebraic part of GraphManifolds §2.7.
-/

@[expose] public section

namespace TauCeti.SeifertPresentation

/-- The coefficients in the exceptional relations and the final relation. -/
structure Coefficients (n : ℕ) where
  /-- The exponent of the exceptional generator. -/
  alpha : Fin n → ℤ
  /-- The exponent of the fibre in the exceptional relation. -/
  beta : Fin n → ℤ
  /-- The exponent of the fibre on the right of the final relation. -/
  obstruction : ℤ

/-- The two handle generators per handle, the ordered exceptional generators, and the fibre. -/
inductive Generator (g n : ℕ)
  | handleA : Fin g → Generator g n
  | handleB : Fin g → Generator g n
  | exceptional : Fin n → Generator g n
  | fibre : Generator g n

variable {g n : ℕ}

/-- A word asserting that the indicated generator commutes with the fibre. -/
def fibreRelator (x : Generator g n) : FreeGroup (Generator g n) :=
  FreeGroup.of x * FreeGroup.of .fibre * (FreeGroup.of x)⁻¹ * (FreeGroup.of .fibre)⁻¹

/-- The word for the exceptional relation at index `i`. -/
def exceptionalRelator (c : Coefficients n) (i : Fin n) : FreeGroup (Generator g n) :=
  (FreeGroup.of (.exceptional i)) ^ c.alpha i * (FreeGroup.of .fibre) ^ c.beta i

/-- The ordered product of exceptional generators followed by the ordered handle commutators,
multiplied by the inverse of the prescribed fibre power. -/
def globalRelator (g : ℕ) (c : Coefficients n) : FreeGroup (Generator g n) :=
  (List.ofFn fun i : Fin n => FreeGroup.of (.exceptional i)).prod *
    (List.ofFn fun i : Fin g =>
      FreeGroup.of (.handleA i) * FreeGroup.of (.handleB i) *
        (FreeGroup.of (.handleA i))⁻¹ * (FreeGroup.of (.handleB i))⁻¹).prod *
    (FreeGroup.of .fibre) ^ (-c.obstruction)

/-- The relators of the ordered closed type o₁ presentation.
The fibre relator at the fibre itself is identically trivial. -/
def relators (g : ℕ) (c : Coefficients n) : Set (FreeGroup (Generator g n)) :=
  Set.range fibreRelator ∪ Set.range (exceptionalRelator c) ∪ {globalRelator g c}

/-- The native presented group associated to the type o₁ relators. -/
abbrev Presented (g : ℕ) (c : Coefficients n) :=
  PresentedGroup (relators g c)

/-- The free integral module on all marked generators. -/
abbrev GeneratorModule (g n : ℕ) := Generator g n →₀ ℤ

/-- The standard vector of a marked generator. -/
noncomputable def generatorVector (x : Generator g n) : GeneratorModule g n := Finsupp.single x 1

/-- The additive relation imposed by an exceptional fibre. -/
noncomputable def exceptionalVector (c : Coefficients n) (i : Fin n) : GeneratorModule g n :=
  c.alpha i • generatorVector (.exceptional i) + c.beta i • generatorVector .fibre

/-- The additive relation imposed by the full exceptional product and obstruction. -/
noncomputable def globalVector (g : ℕ) (c : Coefficients n) : GeneratorModule g n :=
  (List.ofFn fun i : Fin n => generatorVector (.exceptional i)).sum -
    c.obstruction • generatorVector .fibre

/-- The integral span of the exceptional and global additive relations. -/
noncomputable def relationSpan (g : ℕ) (c : Coefficients n) : Submodule ℤ (GeneratorModule g n) :=
  Submodule.span ℤ (Set.range (exceptionalVector c) ∪ {globalVector g c})

/-- All marked generators modulo the additive relations. -/
abbrev RelationQuotient (g : ℕ) (c : Coefficients n) := GeneratorModule g n ⧸ relationSpan g c

/-- The distinguished class of a generator in the relation quotient. -/
noncomputable def generatorClass (c : Coefficients n) (x : Generator g n) : RelationQuotient g c :=
  (relationSpan g c).mkQ (generatorVector x)

/-- Every exceptional relation is in the relation submodule. -/
theorem exceptionalVector_mem_relationSpan (g : ℕ) (c : Coefficients n) (i : Fin n) :
    exceptionalVector (g := g) c i ∈ relationSpan g c :=
  Submodule.subset_span (Or.inl ⟨i, rfl⟩)

/-- The global relation is in the relation submodule. -/
theorem globalVector_mem_relationSpan (g : ℕ) (c : Coefficients n) :
    globalVector g c ∈ relationSpan g c :=
  Submodule.subset_span (Or.inr rfl)

/-- The exceptional generator and fibre satisfy the prescribed integral relation. -/
theorem exceptional_generatorClass_relation (g : ℕ) (c : Coefficients n) (i : Fin n) :
    c.alpha i • generatorClass c (.exceptional i : Generator g n) +
      c.beta i • generatorClass c .fibre = 0 := by
  unfold generatorClass
  rw [← map_smul, ← map_smul, ← map_add, Submodule.mkQ_apply]
  exact (Submodule.Quotient.mk_eq_zero _).2 (exceptionalVector_mem_relationSpan g c i)

/-- The sum of the exceptional classes equals the obstruction times the fibre class. -/
theorem global_generatorClass_relation (g : ℕ) (c : Coefficients n) :
    (List.ofFn fun i : Fin n => generatorClass c (.exceptional i : Generator g n)).sum =
      c.obstruction • generatorClass c .fibre := by
  apply sub_eq_zero.mp
  change (List.ofFn ((relationSpan g c).mkQ ∘
      (fun i : Fin n => generatorVector (.exceptional i)))).sum -
    c.obstruction • (relationSpan g c).mkQ (generatorVector .fibre) = 0
  rw [← List.map_ofFn, ← map_list_sum, ← map_smul, ← map_sub, Submodule.mkQ_apply]
  exact (Submodule.Quotient.mk_eq_zero _).2 (globalVector_mem_relationSpan g c)

private theorem toAdd_prod {A : Type*} [AddCommGroup A] (xs : List (Multiplicative A)) :
    Multiplicative.toAdd xs.prod = (xs.map Multiplicative.toAdd).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change Multiplicative.toAdd x + Multiplicative.toAdd xs.prod = _
    rw [ih]
    rfl

private theorem lift_exceptionalRelator {A : Type*} [AddCommGroup A] (c : Coefficients n)
    (f : GeneratorModule g n →ₗ[ℤ] A) (i : Fin n) :
    Multiplicative.toAdd
        (FreeGroup.lift (fun x => Multiplicative.ofAdd (f (generatorVector x)))
          (exceptionalRelator c i)) = f (exceptionalVector c i) := by
  simp only [exceptionalRelator, map_mul, map_zpow, FreeGroup.lift_apply_of]
  change c.alpha i • f (generatorVector (.exceptional i)) + c.beta i • f (generatorVector .fibre) =
    f (exceptionalVector c i)
  simp only [exceptionalVector, map_add, map_smul]

private theorem lift_globalRelator {A : Type*} [AddCommGroup A] (c : Coefficients n)
    (f : GeneratorModule g n →ₗ[ℤ] A) :
    Multiplicative.toAdd
        (FreeGroup.lift (fun x => Multiplicative.ofAdd (f (generatorVector x)))
          (globalRelator g c)) = f (globalVector g c) := by
  simp only [globalRelator, map_list_prod, List.map_ofFn, Function.comp_def, map_mul,
    map_zpow, map_inv, FreeGroup.lift_apply_of]
  have handle (i : Fin g) :
      Multiplicative.ofAdd (f (generatorVector (.handleA i))) *
        Multiplicative.ofAdd (f (generatorVector (.handleB i))) *
        (Multiplicative.ofAdd (f (generatorVector (.handleA i))))⁻¹ *
        (Multiplicative.ofAdd (f (generatorVector (.handleB i))))⁻¹ = 1 := by
    simp [mul_assoc]
  simp only [handle, List.ofFn_const, List.prod_replicate, one_pow, mul_one]
  change Multiplicative.toAdd
      (List.ofFn fun i : Fin n =>
        Multiplicative.ofAdd (f (generatorVector (.exceptional i)))).prod +
    (-c.obstruction) • f (generatorVector .fibre) = f (globalVector g c)
  rw [toAdd_prod, List.map_ofFn]
  simp only [Function.comp_def, neg_smul, ← sub_eq_add_neg]
  change (List.ofFn (f ∘ (fun i : Fin n => generatorVector (.exceptional i)))).sum -
    c.obstruction • f (generatorVector .fibre) = f (globalVector g c)
  rw [← List.map_ofFn, ← map_list_sum, ← map_smul, ← map_sub]
  rfl

/-- All relators map to the identity on the marked quotient classes. -/
theorem generatorClass_relators (c : Coefficients n) :
    ∀ r ∈ relators g c,
      FreeGroup.lift (fun x => Multiplicative.ofAdd (generatorClass c x)) r = 1 := by
  intro r hr
  rcases hr with (⟨x, rfl⟩ | ⟨i, rfl⟩) | rfl
  · simp only [fibreRelator, map_mul, map_inv, FreeGroup.lift_apply_of]
    simp [mul_assoc]
  · unfold generatorClass
    apply Multiplicative.toAdd.injective
    rw [lift_exceptionalRelator c (relationSpan g c).mkQ, Submodule.mkQ_apply]
    exact (Submodule.Quotient.mk_eq_zero _).2 (exceptionalVector_mem_relationSpan g c i)
  · unfold generatorClass
    apply Multiplicative.toAdd.injective
    rw [lift_globalRelator c (relationSpan g c).mkQ, Submodule.mkQ_apply]
    exact (Submodule.Quotient.mk_eq_zero _).2 (globalVector_mem_relationSpan g c)

/-- The homomorphism from the abelianization that sends every marked generator to its class. -/
noncomputable def abelianizationToQuotient (g : ℕ) (c : Coefficients n) :
    Group.Abelianization (Presented g c) →* Multiplicative (RelationQuotient g c) :=
  Group.Abelianization.lift (PresentedGroup.toGroup (generatorClass_relators c))

@[simp]
theorem abelianizationToQuotient_of (x : Generator g n) (c : Coefficients n) :
    abelianizationToQuotient g c (Group.Abelianization.of (PresentedGroup.of x)) =
      Multiplicative.ofAdd (generatorClass c x) := by
  simp [abelianizationToQuotient]

/-- A generator of the presentation, mapped to the native abelianization. -/
def abelianGenerator (c : Coefficients n) (x : Generator g n) :
    Group.Abelianization (Presented g c) :=
  Group.Abelianization.of (PresentedGroup.of x)

private noncomputable def generatorLinearMap (g : ℕ) (c : Coefficients n) :
    GeneratorModule g n →ₗ[ℤ] Additive (Group.Abelianization (Presented g c)) :=
  Finsupp.linearCombination ℤ (fun x => Additive.ofMul (abelianGenerator c x))

@[simp]
private theorem generatorLinearMap_apply (c : Coefficients n) (x : Generator g n) :
    generatorLinearMap g c (generatorVector x) = Additive.ofMul (abelianGenerator c x) := by
  simp [generatorLinearMap, generatorVector]

private theorem generatorLinearMap_relations (g : ℕ) (c : Coefficients n) :
    relationSpan g c ≤ (generatorLinearMap g c).ker := by
  have lift_eq : FreeGroup.lift (fun x => Multiplicative.ofAdd
      (generatorLinearMap g c (generatorVector x))) =
        Group.Abelianization.of.comp (PresentedGroup.mk (relators g c)) := by
    apply FreeGroup.ext_hom
    intro x
    simp only [FreeGroup.lift_apply_of, generatorLinearMap_apply]
    rfl
  have lift_zero (r : FreeGroup (Generator g n)) (hr : r ∈ relators g c) :
      Multiplicative.toAdd
        (FreeGroup.lift (fun x => Multiplicative.ofAdd
          (generatorLinearMap g c (generatorVector x))) r) = 0 := by
    change Additive.ofMul
      (FreeGroup.lift (fun x => Multiplicative.ofAdd
        (generatorLinearMap g c (generatorVector x))) r) = Additive.ofMul (1 : _)
    have heq : (Group.Abelianization.of.comp (PresentedGroup.mk (relators g c))) r = 1 := by
      rw [MonoidHom.comp_apply, PresentedGroup.one_of_mem hr, map_one]
    exact congrArg Additive.ofMul ((DFunLike.congr_fun lift_eq r).trans heq)
  apply Submodule.span_le.mpr
  intro v hv
  change generatorLinearMap g c v = 0
  rcases hv with ⟨i, rfl⟩ | rfl
  · rw [← lift_exceptionalRelator]
    exact lift_zero _ (Or.inl (Or.inr ⟨i, rfl⟩))
  · rw [← lift_globalRelator]
    exact lift_zero _ (Or.inr rfl)

/-- The reverse map from the integral relation quotient to the additive abelianization. -/
@[no_expose] noncomputable def quotientToAbelianization (g : ℕ) (c : Coefficients n) :
    RelationQuotient g c →ₗ[ℤ] Additive (Group.Abelianization (Presented g c)) :=
  (relationSpan g c).liftQ (generatorLinearMap g c) (generatorLinearMap_relations g c)

@[simp]
theorem quotientToAbelianization_generatorClass (c : Coefficients n) (x : Generator g n) :
    quotientToAbelianization g c (generatorClass c x) = Additive.ofMul (abelianGenerator c x) := by
  simp [quotientToAbelianization, generatorClass, Submodule.mkQ_apply, Submodule.liftQ_apply]

/-- Linear maps out of the relation quotient are determined by the marked generators. -/
theorem relationQuotient_hom_ext {A : Type*} [AddCommGroup A] (c : Coefficients n)
    {f h : RelationQuotient g c →ₗ[ℤ] A}
    (eq : ∀ x, f (generatorClass c x) = h (generatorClass c x)) : f = h := by
  apply (relationSpan g c).linearMap_qext
  apply Finsupp.lhom_ext
  intro x m
  have hm : Finsupp.single x m = m • generatorVector x := by
    simp [generatorVector, Finsupp.smul_single]
  rw [hm, map_smul, map_smul]
  exact congrArg (m • ·) (eq x)

private noncomputable def reverseMonoidHom (g : ℕ) (c : Coefficients n) :
    Multiplicative (RelationQuotient g c) →* Group.Abelianization (Presented g c) :=
  (quotientToAbelianization g c).toAddMonoidHom.toMultiplicative

private theorem reverseMonoidHom_generatorClass (c : Coefficients n) (x : Generator g n) :
    reverseMonoidHom g c (Multiplicative.ofAdd (generatorClass c x)) = abelianGenerator c x :=
  congrArg Additive.toMul (quotientToAbelianization_generatorClass c x)

private theorem reverse_comp_forward (g : ℕ) (c : Coefficients n) :
    (reverseMonoidHom g c).comp (abelianizationToQuotient g c) =
      MonoidHom.id (Group.Abelianization (Presented g c)) := by
  apply Group.Abelianization.hom_ext
  apply PresentedGroup.ext
  intro x
  simp only [MonoidHom.comp_apply, abelianizationToQuotient_of,
    reverseMonoidHom_generatorClass, MonoidHom.id_apply]
  rfl

private theorem forward_comp_reverse (g : ℕ) (c : Coefficients n) :
    (abelianizationToQuotient g c).comp (reverseMonoidHom g c) =
      MonoidHom.id (Multiplicative (RelationQuotient g c)) := by
  have h : ((abelianizationToQuotient g c).comp (reverseMonoidHom g c)).toAdditive.toIntLinearMap =
      LinearMap.id (R := ℤ) (M := RelationQuotient g c) := by
    apply relationQuotient_hom_ext c
    intro x
    change Multiplicative.toAdd
      (abelianizationToQuotient g c (reverseMonoidHom g c
        (Multiplicative.ofAdd (generatorClass c x)))) = generatorClass c x
    rw [reverseMonoidHom_generatorClass]
    exact congrArg Multiplicative.toAdd (abelianizationToQuotient_of x c)
  ext a
  exact DFunLike.congr_fun h (Multiplicative.toAdd a)

/-- The marked isomorphism from the native abelianization to the integral relation quotient. -/
@[no_expose]
noncomputable def abelianizationEquivQuotient (g : ℕ) (c : Coefficients n) :
    Group.Abelianization (Presented g c) ≃* Multiplicative (RelationQuotient g c) where
  toFun := abelianizationToQuotient g c
  invFun := reverseMonoidHom g c
  left_inv := DFunLike.congr_fun (reverse_comp_forward g c)
  right_inv := DFunLike.congr_fun (forward_comp_reverse g c)
  map_mul' := map_mul (abelianizationToQuotient g c)

@[simp]
theorem abelianizationEquivQuotient_generator (c : Coefficients n) (x : Generator g n) :
    abelianizationEquivQuotient g c (abelianGenerator c x) =
      Multiplicative.ofAdd (generatorClass c x) :=
  abelianizationToQuotient_of x c

@[simp]
theorem abelianizationEquivQuotient_symm_generator (c : Coefficients n) (x : Generator g n) :
    (abelianizationEquivQuotient g c).symm (Multiplicative.ofAdd (generatorClass c x)) =
      abelianGenerator c x :=
  reverseMonoidHom_generatorClass c x

private theorem relationSpan_le_ker {A : Type*} [AddCommGroup A] (c : Coefficients n)
    (v : Generator g n → A)
    (he : ∀ i, c.alpha i • v (.exceptional i) + c.beta i • v .fibre = 0)
    (ho : (List.ofFn fun i : Fin n => v (.exceptional i)).sum = c.obstruction • v .fibre) :
    relationSpan g c ≤ (Finsupp.linearCombination ℤ v).ker := by
  let f := Finsupp.linearCombination ℤ v
  have hv (x : Generator g n) : f (generatorVector x) = v x := by
    simp [f, generatorVector]
  apply Submodule.span_le.mpr
  intro r hr
  change f r = 0
  rcases hr with ⟨i, rfl⟩ | rfl
  · simpa only [exceptionalVector, map_add, map_smul, hv] using he i
  · simp only [globalVector, map_sub, map_smul, map_list_sum, List.map_ofFn,
      Function.comp_def, hv, ho, sub_self]

/-- Extend a marked assignment satisfying the exceptional and global relations. -/
@[no_expose]
noncomputable def liftRelationQuotient {A : Type*} [AddCommGroup A] (c : Coefficients n)
    (v : Generator g n → A)
    (he : ∀ i, c.alpha i • v (.exceptional i) + c.beta i • v .fibre = 0)
    (ho : (List.ofFn fun i : Fin n => v (.exceptional i)).sum = c.obstruction • v .fibre) :
    RelationQuotient g c →ₗ[ℤ] A :=
  (relationSpan g c).liftQ (Finsupp.linearCombination ℤ v) (relationSpan_le_ker c v he ho)

@[simp]
theorem liftRelationQuotient_generatorClass {A : Type*} [AddCommGroup A] (c : Coefficients n)
    (v : Generator g n → A) (he ho) (x : Generator g n) :
    liftRelationQuotient c v he ho (generatorClass c x) = v x := by
  unfold liftRelationQuotient generatorClass
  rw [← LinearMap.comp_apply, Submodule.liftQ_mkQ]
  simp [generatorVector]

/-- The free integral module on the two marked generators for each handle. -/
abbrev HandleModule (g : ℕ) := (Fin g ⊕ Fin g) →₀ ℤ

private def handleGenerator : Fin g ⊕ Fin g → Generator g n
  | .inl i => .handleA i
  | .inr i => .handleB i

private def fromGenusZero : Generator 0 n → Generator g n
  | .handleA i | .handleB i => Fin.elim0 i
  | .exceptional i => .exceptional i
  | .fibre => .fibre

private noncomputable def splitGenerator (c : Coefficients n) :
    Generator g n → HandleModule g × RelationQuotient 0 c
  | .handleA i => (Finsupp.single (.inl i) 1, 0)
  | .handleB i => (Finsupp.single (.inr i) 1, 0)
  | .exceptional i => (0, generatorClass c (.exceptional i))
  | .fibre => (0, generatorClass c .fibre)

private noncomputable def splitQuotient (g : ℕ) (c : Coefficients n) :
    RelationQuotient g c →ₗ[ℤ] HandleModule g × RelationQuotient 0 c :=
  liftRelationQuotient c (splitGenerator c)
    (fun i => by
      change _ = (0, 0)
      simp [splitGenerator, exceptional_generatorClass_relation 0 c i])
    (by
      let inr := LinearMap.inr ℤ (HandleModule g) (RelationQuotient 0 c)
      change (List.ofFn (inr ∘ fun i : Fin n => generatorClass c (.exceptional i))).sum =
        c.obstruction • inr (generatorClass c .fibre)
      rw [← List.map_ofFn, ← map_list_sum, ← map_smul, global_generatorClass_relation])

private noncomputable def genusZeroInclusion (g : ℕ) (c : Coefficients n) :
    RelationQuotient 0 c →ₗ[ℤ] RelationQuotient g c :=
  liftRelationQuotient c (generatorClass c ∘ fromGenusZero)
    (exceptional_generatorClass_relation g c) (global_generatorClass_relation g c)

private noncomputable def joinQuotient (g : ℕ) (c : Coefficients n) :
    HandleModule g × RelationQuotient 0 c →ₗ[ℤ] RelationQuotient g c :=
  (Finsupp.linearCombination ℤ (generatorClass c ∘ handleGenerator)).coprod
    (genusZeroInclusion g c)

@[simp]
private theorem splitQuotient_generator (c : Coefficients n) (x : Generator g n) :
    splitQuotient g c (generatorClass c x) = splitGenerator c x :=
  liftRelationQuotient_generatorClass c _ _ _ x

@[simp]
private theorem joinQuotient_handle (c : Coefficients n) (i : Fin g ⊕ Fin g) :
    joinQuotient g c (Finsupp.single i 1, 0) = generatorClass c (handleGenerator i) := by
  simp [joinQuotient, LinearMap.coprod_apply]

@[simp]
private theorem joinQuotient_genusZero (c : Coefficients n) (x : Generator 0 n) :
    joinQuotient g c (0, generatorClass c x) = generatorClass c (fromGenusZero x) := by
  simp only [joinQuotient, LinearMap.coprod_apply, map_zero, zero_add, genusZeroInclusion]
  exact liftRelationQuotient_generatorClass c (generatorClass c ∘ fromGenusZero) _ _ x

private theorem join_comp_split (g : ℕ) (c : Coefficients n) :
    joinQuotient g c ∘ₗ splitQuotient g c = LinearMap.id := by
  apply relationQuotient_hom_ext c
  intro x
  simp only [LinearMap.comp_apply, splitQuotient_generator, LinearMap.id_apply]
  cases x with
  | handleA i => exact joinQuotient_handle c (.inl i)
  | handleB i => exact joinQuotient_handle c (.inr i)
  | exceptional i => exact joinQuotient_genusZero c (.exceptional i)
  | fibre => exact joinQuotient_genusZero c .fibre

private theorem split_comp_join (g : ℕ) (c : Coefficients n) :
    splitQuotient g c ∘ₗ joinQuotient g c = LinearMap.id := by
  apply LinearMap.prod_ext
  · apply Finsupp.lhom_ext
    intro i a
    have ha : Finsupp.single i a = a • Finsupp.single i (1 : ℤ) := by
      simp [Finsupp.smul_single]
    rw [ha, map_smul, map_smul]
    congr 1
    change splitQuotient g c (joinQuotient g c (Finsupp.single i 1, 0)) = (Finsupp.single i 1, 0)
    simp only [joinQuotient_handle, splitQuotient_generator]
    cases i <;> rfl
  · apply relationQuotient_hom_ext c
    intro x
    change splitQuotient g c (joinQuotient g c (0, generatorClass c x)) = (0, generatorClass c x)
    simp only [joinQuotient_genusZero, splitQuotient_generator]
    cases x with
    | handleA i | handleB i => exact Fin.elim0 i
    | exceptional i => rfl
    | fibre => rfl

/-- The marked handle factor splits off from the genus-zero relation quotient. -/
@[no_expose]
noncomputable def relationQuotientEquivProd (g : ℕ) (c : Coefficients n) :
    RelationQuotient g c ≃ₗ[ℤ] HandleModule g × RelationQuotient 0 c :=
  LinearEquiv.ofLinearMap (splitQuotient g c) (joinQuotient g c)
    (split_comp_join g c) (join_comp_split g c)

@[simp]
theorem relationQuotientEquivProd_handleA (c : Coefficients n) (i : Fin g) :
    relationQuotientEquivProd g c (generatorClass c (.handleA i)) =
      (Finsupp.single (.inl i) 1, 0) :=
  splitQuotient_generator c (.handleA i)

@[simp]
theorem relationQuotientEquivProd_handleB (c : Coefficients n) (i : Fin g) :
    relationQuotientEquivProd g c (generatorClass c (.handleB i)) =
      (Finsupp.single (.inr i) 1, 0) :=
  splitQuotient_generator c (.handleB i)

@[simp]
theorem relationQuotientEquivProd_exceptional (g : ℕ) (c : Coefficients n) (i : Fin n) :
    relationQuotientEquivProd g c (generatorClass c (.exceptional i)) =
      (0, generatorClass c (.exceptional i)) :=
  splitQuotient_generator c (.exceptional i)

@[simp]
theorem relationQuotientEquivProd_fibre (g : ℕ) (c : Coefficients n) :
    relationQuotientEquivProd g c (generatorClass c .fibre) = (0, generatorClass c .fibre) :=
  splitQuotient_generator c .fibre

/-- The native abelianization with its free handle factor and genus-zero relation quotient. -/
noncomputable def abelianizationEquivProd (g : ℕ) (c : Coefficients n) :
    Group.Abelianization (Presented g c) ≃*
      Multiplicative (HandleModule g × RelationQuotient 0 c) :=
  (abelianizationEquivQuotient g c).trans
    (AddEquiv.toMultiplicative (relationQuotientEquivProd g c).toAddEquiv)

end TauCeti.SeifertPresentation
