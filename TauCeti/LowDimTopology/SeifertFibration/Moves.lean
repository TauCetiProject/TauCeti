/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring
public import TauCeti.LowDimTopology.SeifertFibration.Presentation

/-!
# Changes of marking in the oriented Seifert relation quotient

The following equivalences describe the change of the integral first-homology presentation
under changes of exceptional indexing and of the chosen Seifert data.
-/

@[expose] public section

namespace TauCeti.SeifertPresentation

open scoped BigOperators

variable {g m n : ℕ}

/-- Transport the exceptional coefficients along a bijection of the ordered indices. -/
def Coefficients.reindex (c : Coefficients n) (e : Fin n ≃ Fin m) : Coefficients m where
  alpha i := c.alpha (e.symm i)
  beta i := c.beta (e.symm i)
  obstruction := c.obstruction

/-- The coefficients of a finite family in the order given by a bijection from `Fin n`.
For a family indexed by a fintype `I`, one choice is `(Fintype.equivFin I).symm`. -/
def Coefficients.ofEnumeration {I : Type*} (e : Fin n ≃ I) (a b : I → ℤ) (obstruction : ℤ) :
    Coefficients n :=
  ⟨a ∘ e, b ∘ e, obstruction⟩

/-- Two enumerations of a finite family differ by transport along the change of index. -/
theorem Coefficients.ofEnumeration_reindex {I : Type*} (e : Fin n ≃ I) (f : Fin m ≃ I)
    (a b : I → ℤ) (obstruction : ℤ) :
    (ofEnumeration e a b obstruction).reindex (e.trans f.symm) =
      ofEnumeration f a b obstruction := by
  simp [ofEnumeration, reindex, Function.comp_def]

/-- Relabel an exceptional generator, keeping the handles and the fibre marked. -/
def Generator.reindex (e : Fin n → Fin m) : Generator g n → Generator g m
  | .handleA i => .handleA i
  | .handleB i => .handleB i
  | .exceptional i => .exceptional (e i)
  | .fibre => .fibre

private theorem reindex_relations (c : Coefficients n) (e : Fin n ≃ Fin m) (i : Fin n) :
    c.alpha i • generatorClass (c.reindex e) (.exceptional (e i) : Generator g m) +
      c.beta i • generatorClass (c.reindex e) .fibre = 0 := by
  simpa only [Coefficients.reindex, Equiv.symm_apply_apply] using
    exceptional_generatorClass_relation g (c.reindex e) (e i)

private noncomputable def reindexForward (g : ℕ) (c : Coefficients n) (e : Fin n ≃ Fin m) :
    RelationQuotient g c →ₗ[ℤ] RelationQuotient g (c.reindex e) :=
  liftRelationQuotient c (generatorClass (c.reindex e) ∘ Generator.reindex e)
    (reindex_relations c e) (by
      let q := generatorClass (g := g) (c.reindex e)
      change (List.ofFn fun i : Fin n => q (.exceptional (e i))).sum =
        (c.reindex e).obstruction • q .fibre
      rw [List.sum_ofFn, e.sum_comp (fun i => q (.exceptional i))]
      simpa only [List.sum_ofFn] using global_generatorClass_relation g (c.reindex e))

private noncomputable def reindexBackward (g : ℕ) (c : Coefficients n) (e : Fin n ≃ Fin m) :
    RelationQuotient g (c.reindex e) →ₗ[ℤ] RelationQuotient g c :=
  liftRelationQuotient (c.reindex e) (generatorClass c ∘ Generator.reindex e.symm)
    (fun i => exceptional_generatorClass_relation g c (e.symm i)) (by
      let q := generatorClass (g := g) c
      change (List.ofFn fun i : Fin m => q (.exceptional (e.symm i))).sum =
        c.obstruction • q .fibre
      rw [List.sum_ofFn, e.symm.sum_comp (fun i => q (.exceptional i))]
      simpa only [List.sum_ofFn] using global_generatorClass_relation g c)

private theorem reindexForward_generator (c : Coefficients n) (e : Fin n ≃ Fin m)
    (x : Generator g n) :
    reindexForward g c e (generatorClass c x) = generatorClass (c.reindex e) (x.reindex e) :=
  liftRelationQuotient_generatorClass c _ _ _ x

private theorem reindexBackward_generator (c : Coefficients n) (e : Fin n ≃ Fin m)
    (x : Generator g m) :
    reindexBackward g c e (generatorClass (c.reindex e) x) =
      generatorClass c (x.reindex e.symm) :=
  liftRelationQuotient_generatorClass (c.reindex e) _ _ _ x

/-- The integral quotient comparison for a reindexing of the exceptional coefficients. -/
@[no_expose]
noncomputable def reindexQuotient (g : ℕ) (c : Coefficients n) (e : Fin n ≃ Fin m) :
    RelationQuotient g c ≃ₗ[ℤ] RelationQuotient g (c.reindex e) := by
  apply LinearEquiv.ofLinearMap (reindexForward g c e) (reindexBackward g c e)
  · apply relationQuotient_hom_ext (c.reindex e)
    intro x
    simp only [LinearMap.comp_apply, LinearMap.id_apply, reindexForward_generator,
      reindexBackward_generator]
    cases x <;> simp [Generator.reindex]
  · apply relationQuotient_hom_ext c
    intro x
    simp only [LinearMap.comp_apply, LinearMap.id_apply, reindexForward_generator,
      reindexBackward_generator]
    cases x <;> simp [Generator.reindex]

/-- The quotient comparison sends each generator to its relabelled mark. -/
@[simp]
theorem reindexQuotient_generator (c : Coefficients n) (e : Fin n ≃ Fin m)
    (x : Generator g n) :
    reindexQuotient g c e (generatorClass c x) =
      generatorClass (c.reindex e) (x.reindex e) := by
  change reindexForward g c e (generatorClass c x) = _
  exact liftRelationQuotient_generatorClass c _ _ _ x

/-- The abelianizations of two enumerations are isomorphic with their relabelled marks. -/
@[no_expose]
noncomputable def reindexAbelianization (g : ℕ) (c : Coefficients n) (e : Fin n ≃ Fin m) :
    Group.Abelianization (Presented g c) ≃* Group.Abelianization (Presented g (c.reindex e)) :=
  (abelianizationEquivQuotient g c).trans
    ((reindexQuotient g c e).toAddEquiv.toMultiplicative.trans
      (abelianizationEquivQuotient g (c.reindex e)).symm)

/-- The abelianization comparison commutes with the marked quotient comparison. -/
theorem reindexAbelianization_natural (c : Coefficients n) (e : Fin n ≃ Fin m)
    (z : Group.Abelianization (Presented g c)) :
    abelianizationEquivQuotient g (c.reindex e) (reindexAbelianization g c e z) =
      Multiplicative.ofAdd (reindexQuotient g c e
        (Multiplicative.toAdd (abelianizationEquivQuotient g c z))) := by
  simp [reindexAbelianization]

/-- The abelianization comparison also relabels the native generator classes. -/
@[simp]
theorem reindexAbelianization_generator (c : Coefficients n) (e : Fin n ≃ Fin m)
    (x : Generator g n) :
    reindexAbelianization g c e (abelianGenerator c x) =
      abelianGenerator (c.reindex e) (x.reindex e) := by
  apply (abelianizationEquivQuotient g (c.reindex e)).injective
  simp [reindexAbelianization_natural]

private theorem reindex_split (g : ℕ) (c : Coefficients n) (e : Fin n ≃ Fin m) :
    (relationQuotientEquivProd g (c.reindex e)).toLinearMap ∘ₗ
        (reindexQuotient g c e).toLinearMap =
      (LinearMap.id.prodMap (reindexQuotient 0 c e).toLinearMap) ∘ₗ
        (relationQuotientEquivProd g c).toLinearMap := by
  apply relationQuotient_hom_ext c
  intro x
  cases x <;> simp [Generator.reindex]

/-- The free handle coordinates are unchanged by reindexing. The second coordinate is transported
by the genus-zero marked quotient comparison. -/
theorem abelianizationEquivProd_reindex (c : Coefficients n) (e : Fin n ≃ Fin m)
    (z : Group.Abelianization (Presented g c)) :
    Multiplicative.toAdd (abelianizationEquivProd g (c.reindex e)
      (reindexAbelianization g c e z)) =
      ((Multiplicative.toAdd (abelianizationEquivProd g c z)).1,
        reindexQuotient 0 c e (Multiplicative.toAdd (abelianizationEquivProd g c z)).2) := by
  have h := DFunLike.congr_fun (reindex_split g c e)
    (Multiplicative.toAdd (abelianizationEquivQuotient g c z))
  change relationQuotientEquivProd g (c.reindex e)
      (Multiplicative.toAdd
        (abelianizationEquivQuotient g (c.reindex e) (reindexAbelianization g c e z))) = _
  rw [reindexAbelianization_natural]
  exact h

/-- Insert the regular pair `(1,t)` at the beginning, reducing the obstruction by `t`. -/
def Coefficients.insertRegular (c : Coefficients n) (t : ℤ) : Coefficients (n + 1) :=
  ⟨Fin.cons 1 c.alpha, Fin.cons t c.beta, c.obstruction - t⟩

private noncomputable def insertRegularForward (g : ℕ) (c : Coefficients n) (t : ℤ) :
    RelationQuotient g c →ₗ[ℤ] RelationQuotient g (c.insertRegular t) :=
  liftRelationQuotient c (generatorClass (c.insertRegular t) ∘ Generator.reindex Fin.succ)
    (fun i => by
      simpa only [Function.comp_apply, Generator.reindex, Coefficients.insertRegular,
        Fin.cons_succ] using
        exceptional_generatorClass_relation g (c.insertRegular t) i.succ)
    (by
      let q := generatorClass (g := g) (c.insertRegular t)
      have h₀ := exceptional_generatorClass_relation g (c.insertRegular t) 0
      change (1 : ℤ) • q (.exceptional 0) + t • q .fibre = 0 at h₀
      rw [one_smul] at h₀
      have h := global_generatorClass_relation g (c.insertRegular t)
      change (List.ofFn fun i : Fin (n + 1) => q (.exceptional i)).sum =
        (c.obstruction - t) • q .fibre at h
      change (List.ofFn fun i : Fin n => q (.exceptional i.succ)).sum =
        c.obstruction • q .fibre
      rw [List.sum_ofFn, Fin.sum_univ_succ, sub_smul] at h
      rw [List.sum_ofFn]
      calc
        ∑ i : Fin n, q (.exceptional i.succ) =
            (q (.exceptional 0) + ∑ i : Fin n, q (.exceptional i.succ)) + t • q .fibre := by
          rw [add_comm (q (.exceptional 0)), add_assoc, h₀, add_zero]
        _ = _ := by rw [h, sub_add_cancel])

private noncomputable def deleteRegularValue (g : ℕ) (c : Coefficients n) (t : ℤ) :
    Generator g (n + 1) → RelationQuotient g c
  | .handleA i => generatorClass c (.handleA i)
  | .handleB i => generatorClass c (.handleB i)
  | .exceptional i => Fin.cases (-(t • generatorClass c .fibre))
      (fun j => generatorClass c (.exceptional j)) i
  | .fibre => generatorClass c .fibre

private noncomputable def deleteRegularMap (g : ℕ) (c : Coefficients n) (t : ℤ) :
    RelationQuotient g (c.insertRegular t) →ₗ[ℤ] RelationQuotient g c :=
  liftRelationQuotient (c.insertRegular t) (deleteRegularValue g c t)
    (fun i => Fin.cases
      (by simp [Coefficients.insertRegular, deleteRegularValue])
      (fun j => by simpa [Coefficients.insertRegular, deleteRegularValue] using
        exceptional_generatorClass_relation g c j) i)
    (by
      have h := global_generatorClass_relation g c
      simp only [List.sum_ofFn, Fin.sum_univ_succ, deleteRegularValue, Fin.cases_zero,
        Fin.cases_succ, Coefficients.insertRegular, sub_smul]
      rw [List.sum_ofFn] at h
      rw [h, sub_eq_add_neg, add_comm])

/-- Inserting a regular pair leaves the marked integral quotient unchanged, with the new
exceptional generator determined by its relation. The inverse deletes that pair. -/
@[no_expose]
noncomputable def insertRegularQuotient (g : ℕ) (c : Coefficients n) (t : ℤ) :
    RelationQuotient g c ≃ₗ[ℤ] RelationQuotient g (c.insertRegular t) := by
  apply LinearEquiv.ofLinearMap (insertRegularForward g c t) (deleteRegularMap g c t)
  · apply relationQuotient_hom_ext (c.insertRegular t)
    intro x
    cases x with
    | handleA _ | handleB _ | fibre =>
      simp only [LinearMap.comp_apply, LinearMap.id_apply, insertRegularForward,
        deleteRegularMap, liftRelationQuotient_generatorClass, deleteRegularValue,
        Function.comp_apply, Generator.reindex]
    | exceptional i =>
      refine Fin.cases ?_ (fun j => ?_) i
      · have h := exceptional_generatorClass_relation g (c.insertRegular t) 0
        change (1 : ℤ) • generatorClass (c.insertRegular t)
            (.exceptional 0 : Generator g (n + 1)) +
          t • generatorClass (c.insertRegular t) .fibre = 0 at h
        rw [one_smul] at h
        simp only [LinearMap.comp_apply, LinearMap.id_apply, deleteRegularMap, deleteRegularValue,
          liftRelationQuotient_generatorClass, Fin.cases_zero, map_neg, map_smul,
          insertRegularForward, Function.comp_apply, Generator.reindex]
        exact (eq_neg_of_add_eq_zero_left h).symm
      · simp only [LinearMap.comp_apply, LinearMap.id_apply, insertRegularForward,
          deleteRegularMap, liftRelationQuotient_generatorClass, deleteRegularValue,
          Function.comp_apply, Generator.reindex, Fin.cases_succ]
  · apply relationQuotient_hom_ext c
    intro x
    cases x <;>
      simp only [LinearMap.comp_apply, LinearMap.id_apply, insertRegularForward,
          deleteRegularMap, liftRelationQuotient_generatorClass, deleteRegularValue,
          Function.comp_apply, Generator.reindex, Fin.cases_succ]

/-- Insertion preserves all existing marks, shifting the exceptional indices by one. -/
@[simp]
theorem insertRegularQuotient_generator (c : Coefficients n) (t : ℤ) (x : Generator g n) :
    insertRegularQuotient g c t (generatorClass c x) =
      generatorClass (c.insertRegular t) (x.reindex Fin.succ) := by
  change insertRegularForward g c t (generatorClass c x) = _
  exact liftRelationQuotient_generatorClass c _ _ _ x

/-- Deletion sends the inserted mark to minus its fibre coefficient times the fibre mark. -/
@[simp]
theorem insertRegularQuotient_symm_first (g : ℕ) (c : Coefficients n) (t : ℤ) :
    (insertRegularQuotient g c t).symm (generatorClass (c.insertRegular t) (.exceptional 0)) =
      -(t • generatorClass c .fibre) := by
  change deleteRegularMap g c t (generatorClass (c.insertRegular t) (.exceptional 0)) = _
  simp only [deleteRegularMap, liftRelationQuotient_generatorClass, deleteRegularValue,
    Fin.cases_zero]

/-- Inserting the regular pair `(1,b)` gives the list convention with zero obstruction. -/
@[simp]
theorem Coefficients.insertRegular_obstruction_self (c : Coefficients n) :
    (c.insertRegular c.obstruction).obstruction = 0 :=
  sub_self _

/-- Change the exceptional marks by a common sign and individual fibre shifts. The mark at
`i` in the original quotient is represented by `s • qᵢ + d i • h` in the new quotient. -/
def Coefficients.signedShift (c : Coefficients n) (s : ℤ) (d : Fin n → ℤ) :
    Coefficients n :=
  ⟨c.alpha, fun i => s * (c.alpha i * d i + c.beta i),
    s * (c.obstruction - ∑ i, d i)⟩

private noncomputable def signedValue (g : ℕ) (c : Coefficients n) (s : ℤ) (d : Fin n → ℤ) :
    Generator g n → RelationQuotient g c
  | .exceptional i =>
      s • generatorClass c (.exceptional i) + d i • generatorClass c .fibre
  | x => generatorClass c x

private noncomputable def signedMap (g : ℕ) (a b : Coefficients n) (s : ℤ) (d : Fin n → ℤ)
    (hα : a.alpha = b.alpha)
    (hβ : ∀ i, a.alpha i * d i + a.beta i = s * b.beta i)
    (hb : s * b.obstruction + ∑ i, d i = a.obstruction) :
    RelationQuotient g a →ₗ[ℤ] RelationQuotient g b :=
  liftRelationQuotient a (signedValue g b s d) (fun i => by
    simp only [signedValue, smul_add, smul_smul, add_assoc, ← add_smul, hβ i]
    rw [congrFun hα i, mul_comm (b.alpha i) s, ← smul_smul, ← smul_smul, ← smul_add,
      exceptional_generatorClass_relation, smul_zero])
    (by
      simp only [List.sum_ofFn, signedValue, Finset.sum_add_distrib, ← Finset.smul_sum,
        ← Finset.sum_smul]
      have h := global_generatorClass_relation g b
      rw [List.sum_ofFn] at h
      rw [h, smul_smul, ← add_smul, hb])

private theorem signedMap_generator (g : ℕ) (a b : Coefficients n) (s : ℤ) (d : Fin n → ℤ)
    (hα hβ hb) (x : Generator g n) :
    signedMap g a b s d hα hβ hb (generatorClass a x) = signedValue g b s d x :=
  liftRelationQuotient_generatorClass a _ _ _ x

private noncomputable def signedShiftForward (g : ℕ) (c : Coefficients n) (s : ℤ)
    (hs : s * s = 1) (d : Fin n → ℤ) :
    RelationQuotient g c →ₗ[ℤ] RelationQuotient g (c.signedShift s d) :=
  signedMap g c (c.signedShift s d) s d rfl
    (fun i => by simp only [Coefficients.signedShift, ← mul_assoc, hs, one_mul])
    (by simp only [Coefficients.signedShift, ← mul_assoc, hs, one_mul, sub_add_cancel])

private noncomputable def signedShiftBackward (g : ℕ) (c : Coefficients n) (s : ℤ)
    (d : Fin n → ℤ) :
    RelationQuotient g (c.signedShift s d) →ₗ[ℤ] RelationQuotient g c :=
  signedMap g (c.signedShift s d) c s (fun i => -(s * d i)) rfl
    (fun i => by simp only [Coefficients.signedShift]; ring)
    (by
      simp only [Coefficients.signedShift, Finset.sum_neg_distrib, ← Finset.mul_sum]
      ring)

private theorem signedShiftForward_generator (c : Coefficients n) (s : ℤ) (hs : s * s = 1)
    (d : Fin n → ℤ) (x : Generator g n) :
    signedShiftForward g c s hs d (generatorClass c x) =
      signedValue g (c.signedShift s d) s d x := by
  unfold signedShiftForward
  exact signedMap_generator g c (c.signedShift s d) s d _ _ _ x

private theorem signedShiftBackward_generator (c : Coefficients n) (s : ℤ)
    (d : Fin n → ℤ) (x : Generator g n) :
    signedShiftBackward g c s d (generatorClass (c.signedShift s d) x) =
      signedValue g c s (fun i => -(s * d i)) x := by
  unfold signedShiftBackward
  exact signedMap_generator g (c.signedShift s d) c s _ _ _ _ x

private theorem signedShift_inverse_marks (c : Coefficients n) (s : ℤ) (hs : s * s = 1)
    (d : Fin n → ℤ) (x : Generator g n) :
    signedShiftBackward g c s d (signedShiftForward g c s hs d (generatorClass c x)) =
      generatorClass c x := by
  cases x with
  | handleA _ | handleB _ | fibre =>
    simp only [signedShiftForward_generator, signedShiftBackward_generator, signedValue]
  | exceptional i =>
    simp only [signedShiftForward_generator, signedValue]
    simp only [map_add, map_smul, signedShiftBackward_generator, signedValue,
      smul_add, smul_smul, hs, one_smul]
    rw [add_assoc, ← add_smul]
    have h : s * -(s * d i) + d i = 0 := by rw [mul_neg, ← mul_assoc, hs, one_mul, neg_add_cancel]
    rw [h, zero_smul, add_zero]

private theorem signedShift_forward_backward_marks (c : Coefficients n) (s : ℤ)
    (hs : s * s = 1) (d : Fin n → ℤ) (x : Generator g n) :
    signedShiftForward g c s hs d
        (signedShiftBackward g c s d (generatorClass (c.signedShift s d) x)) =
      generatorClass (c.signedShift s d) x := by
  cases x with
  | handleA _ | handleB _ | fibre =>
    simp only [signedShiftForward_generator, signedShiftBackward_generator, signedValue]
  | exceptional i =>
    simp only [signedShiftBackward_generator, signedValue]
    simp only [map_add, map_smul, signedShiftForward_generator, signedValue,
      smul_add, smul_smul, hs, one_smul, add_assoc, ← add_smul, add_neg_cancel, zero_smul,
      add_zero]

/-- The marked quotient comparison for an involutive sign and arbitrary integral shifts. -/
@[no_expose]
noncomputable def signedShiftQuotient (g : ℕ) (c : Coefficients n) (s : ℤ) (hs : s * s = 1)
    (d : Fin n → ℤ) : RelationQuotient g c ≃ₗ[ℤ] RelationQuotient g (c.signedShift s d) :=
  LinearEquiv.ofLinearMap (signedShiftForward g c s hs d) (signedShiftBackward g c s d)
    (relationQuotient_hom_ext (c.signedShift s d) (signedShift_forward_backward_marks c s hs d))
    (relationQuotient_hom_ext c (signedShift_inverse_marks c s hs d))

/-- The exceptional mark changes by the prescribed sign and fibre shift. -/
@[simp]
theorem signedShiftQuotient_exceptional (g : ℕ) (c : Coefficients n) (s : ℤ) (hs : s * s = 1)
    (d : Fin n → ℤ) (i : Fin n) :
    signedShiftQuotient g c s hs d (generatorClass c (.exceptional i)) =
      s • generatorClass (c.signedShift s d) (.exceptional i) +
        d i • generatorClass (c.signedShift s d) .fibre :=
  signedShiftForward_generator c s hs d (.exceptional i)

/-- The fibre mark is unchanged under signed shifts. -/
@[simp]
theorem signedShiftQuotient_fibre (g : ℕ) (c : Coefficients n) (s : ℤ) (hs : s * s = 1)
    (d : Fin n → ℤ) :
    signedShiftQuotient g c s hs d (generatorClass c .fibre) =
      generatorClass (c.signedShift s d) .fibre :=
  signedShiftForward_generator c s hs d .fibre

/-- Replace `βₖ` by `βₖ + αₖ` and the obstruction by `b - 1`. -/
def Coefficients.sectionShift (c : Coefficients n) (k : Fin n) : Coefficients n :=
  c.signedShift 1 (fun i => if i = k then 1 else 0)

/-- The change of section sends the exceptional mark at `k` to its new mark plus the fibre. -/
@[no_expose]
noncomputable def sectionShiftQuotient (g : ℕ) (c : Coefficients n) (k : Fin n) :
    RelationQuotient g c ≃ₗ[ℤ] RelationQuotient g (c.sectionShift k) :=
  signedShiftQuotient g c 1 (by decide) (fun i => if i = k then 1 else 0)

/-- The normalized orientation reversal has `βᵢ' = αᵢ - βᵢ` and `b' = -b - n`. -/
def Coefficients.orientationReverse (c : Coefficients n) : Coefficients n :=
  c.signedShift (-1) (fun _ => -1)

/-- The normalized orientation comparison fixes the fibre and takes each exceptional mark
to minus its new mark minus the fibre. -/
@[no_expose]
noncomputable def orientationReverseQuotient (g : ℕ) (c : Coefficients n) :
    RelationQuotient g c ≃ₗ[ℤ] RelationQuotient g c.orientationReverse :=
  signedShiftQuotient g c (-1) (by decide) (fun _ => -1)

/-- The exceptional fibre coefficient increases by the multiplicity only at the shifted mark. -/
@[simp]
theorem Coefficients.sectionShift_beta (c : Coefficients n) (k i : Fin n) :
    (c.sectionShift k).beta i = c.beta i + if i = k then c.alpha i else 0 := by
  by_cases h : i = k <;> simp [sectionShift, signedShift, h, add_comm]

/-- A shift of one exceptional mark decreases the obstruction by one. -/
@[simp]
theorem Coefficients.sectionShift_obstruction (c : Coefficients n) (k : Fin n) :
    (c.sectionShift k).obstruction = c.obstruction - 1 := by
  simp [sectionShift, signedShift, Finset.sum_ite_eq']

/-- The shift adds the fibre to the exceptional mark at `k` and preserves the others. -/
@[simp]
theorem sectionShiftQuotient_exceptional (g : ℕ) (c : Coefficients n) (k i : Fin n) :
    sectionShiftQuotient g c k (generatorClass c (.exceptional i)) =
      generatorClass (c.sectionShift k) (.exceptional i) +
        if i = k then generatorClass (c.sectionShift k) .fibre else 0 := by
  have h := signedShiftQuotient_exceptional g c 1 (by decide) (fun j => if j = k then 1 else 0) i
  change sectionShiftQuotient g c k (generatorClass c (.exceptional i)) =
    (1 : ℤ) • generatorClass (c.sectionShift k) (.exceptional i) +
      (if i = k then (1 : ℤ) else 0) • generatorClass (c.sectionShift k) .fibre at h
  by_cases hi : i = k
  · rw [ite_eq_left hi] at h ⊢
    simp only [one_smul] at h
    exact h
  · rw [ite_eq_right hi] at h ⊢
    simp only [one_smul, zero_smul] at h
    exact h

/-- The change of section fixes the fibre mark. -/
@[simp]
theorem sectionShiftQuotient_fibre (g : ℕ) (c : Coefficients n) (k : Fin n) :
    sectionShiftQuotient g c k (generatorClass c .fibre) =
      generatorClass (c.sectionShift k) .fibre :=
  signedShiftQuotient_fibre g c 1 (by decide) _

/-- The normalized reversed exceptional coefficient is its complement in the multiplicity. -/
@[simp]
theorem Coefficients.orientationReverse_beta (c : Coefficients n) (i : Fin n) :
    c.orientationReverse.beta i = c.alpha i - c.beta i := by
  simp only [orientationReverse, signedShift]
  ring

/-- The normalized reversed obstruction accounts for all exceptional marks. -/
@[simp]
theorem Coefficients.orientationReverse_obstruction (c : Coefficients n) :
    c.orientationReverse.obstruction = -c.obstruction - n := by
  simp [orientationReverse, signedShift]
  ring

/-- The normalized reversal negates every exceptional mark and subtracts the fibre. -/
@[simp]
theorem orientationReverseQuotient_exceptional (g : ℕ) (c : Coefficients n) (i : Fin n) :
    orientationReverseQuotient g c (generatorClass c (.exceptional i)) =
      -generatorClass c.orientationReverse (.exceptional i) -
        generatorClass c.orientationReverse .fibre := by
  have h := signedShiftQuotient_exceptional g c (-1) (by decide) (fun _ => -1) i
  change orientationReverseQuotient g c (generatorClass c (.exceptional i)) =
    (-1 : ℤ) • generatorClass c.orientationReverse (.exceptional i) +
      (-1 : ℤ) • generatorClass c.orientationReverse .fibre at h
  rw [sub_eq_add_neg]
  simp only [neg_one_smul] at h
  exact h

/-- The normalized reversal fixes the fibre mark. -/
@[simp]
theorem orientationReverseQuotient_fibre (g : ℕ) (c : Coefficients n) :
    orientationReverseQuotient g c (generatorClass c .fibre) =
      generatorClass c.orientationReverse .fibre :=
  signedShiftQuotient_fibre g c (-1) (by decide) _

end TauCeti.SeifertPresentation
