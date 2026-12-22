/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Complex
-- Reuse its graded-complex construction privately; callers use the characteristic equations.
import all TauCeti.Algebra.Homology.DG.Twisted.Complex
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import TauCeti.Algebra.Homology.Subobject
import TauCeti.LinearAlgebra.ExtendByZero
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Data.Fintype.Order
public import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The index filtration of a twisted complex

The index filtration `F_p` consists of functions supported on generators of index at most `p`.
For a finite generator set it is bounded below, exhaustive, and increasing. One-sidedness of the
cocycle ensures that the twisted differential preserves it: the coefficient differential keeps
the generator index, and every twisting term strictly lowers it.

Intersecting `F_p` with the total grading gives an actual cochain complex, with inclusion maps
between its stages. The quotient `F_p / F_{p-1}` is identified with the copies of the coefficient
module indexed by generators of index exactly `p`. Under this identification its induced
differential acts coordinatewise by the coefficient differential. These are the filtered-complex
and associated-graded inputs to the spectral sequence of a twisted complex. Restriction to the
generators of a fixed index gives a short exact sequence of the filtration stages and the
zero-cocycle complex, with the restriction map as cokernel of the stage inclusion. For
coefficients concentrated in degree zero, extension by zero identifies the families on the
generators of one index with the chains of the corresponding total degree
(`TauCeti.indexExtendEquivTwistedTotalGrading`).

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Definition 3.38.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 3--4.
-/

public section

open CategoryTheory Limits MulOpposite

namespace TauCeti

universe uR uA uM uP

section IndexFiltration

variable {R : Type uR} {M : Type uM} {P : Type uP}
  [Semiring R] [AddCommMonoid M] [Module R M] (ind : P → ℤ)

/-- The stage of the index filtration supported on generators of index at most `p`. -/
def twistedIndexFiltration (p : ℤ) : Submodule R (P → M) :=
  Submodule.pi {x | p < ind x} fun _ ↦ ⊥

@[simp]
theorem mem_twistedIndexFiltration_iff {p : ℤ} {f : P → M} :
    f ∈ twistedIndexFiltration (R := R) ind p ↔ ∀ x, p < ind x → f x = 0 := by
  simp [twistedIndexFiltration, Submodule.mem_pi]

/-- The index filtration is increasing. -/
theorem twistedIndexFiltration_mono : Monotone (twistedIndexFiltration (R := R) (M := M) ind) :=
  fun _ _ hp _ hf ↦ (mem_twistedIndexFiltration_iff (R := R) ind).mpr fun x hx ↦
    (mem_twistedIndexFiltration_iff (R := R) ind).mp hf x (lt_of_le_of_lt hp hx)

/-- Above every generator index the filtration stage is all of `P → M`. -/
theorem twistedIndexFiltration_eq_top {p : ℤ} (hp : ∀ x, ind x ≤ p) :
    twistedIndexFiltration (R := R) (M := M) ind p = ⊤ := by
  ext f
  simp only [mem_twistedIndexFiltration_iff, Submodule.mem_top, iff_true]
  exact fun x hx ↦ False.elim (not_lt_of_ge (hp x) hx)

/-- Below every generator index the filtration vanishes. -/
theorem twistedIndexFiltration_eq_bot {p : ℤ} (hp : ∀ x, p < ind x) :
    twistedIndexFiltration (R := R) (M := M) ind p = ⊥ := by
  ext f
  simp only [mem_twistedIndexFiltration_iff, Submodule.mem_bot]
  exact ⟨fun hf ↦ funext fun x ↦ hf x (hp x), fun hf ↦ by simp [hf]⟩

section FiniteIndexFiltration

variable [Finite P]

/-- A finite index filtration is bounded, including when there are no generators. -/
theorem twistedIndexFiltration_bounded :
    ∃ a b : ℤ, twistedIndexFiltration (R := R) (M := M) ind a = ⊥ ∧
      twistedIndexFiltration (R := R) (M := M) ind b = ⊤ := by
  obtain ⟨a, ha⟩ := Finite.exists_ge ind
  obtain ⟨b, hb⟩ := Finite.exists_le ind
  exact ⟨a - 1, b, twistedIndexFiltration_eq_bot ind
    (fun x ↦ lt_of_lt_of_le (by omega) (ha x)), twistedIndexFiltration_eq_top ind hb⟩

/-- Every element lies in some stage of a finite index filtration. -/
theorem iSup_twistedIndexFiltration_eq_top :
    (⨆ p, twistedIndexFiltration (R := R) (M := M) ind p) = ⊤ := by
  obtain ⟨_, b, _, hb⟩ := twistedIndexFiltration_bounded (R := R) (M := M) ind
  exact top_unique (hb ▸ le_iSup (twistedIndexFiltration (R := R) (M := M) ind) b)

end FiniteIndexFiltration

section IndexGrading

variable {R : Type uR} {M : Type uM} {P : Type uP}
  [Semiring R] [AddCommMonoid M] [Module R M]
  {ℳ : ℤ → Submodule R M} {ind : P → ℤ}

/-- The degree-`n` part of `F_p`, in the total grading of the twisted complex. -/
def twistedIndexGrading (ℳ : ℤ → Submodule R M) (ind : P → ℤ) (p n : ℤ) :
    Submodule R (P → M) :=
  twistedIndexFiltration ind p ⊓ twistedTotalGrading ℳ ind n

@[simp]
theorem mem_twistedIndexGrading_iff {p n : ℤ} {f : P → M} :
    f ∈ twistedIndexGrading ℳ ind p n ↔
      (∀ x, p < ind x → f x = 0) ∧ ∀ x, f x ∈ ℳ (n + ind x) := by
  simp [twistedIndexGrading]

/-- The index filtration on each total degree is increasing. -/
theorem twistedIndexGrading_mono {p q n : ℤ} (hpq : p ≤ q) :
    twistedIndexGrading ℳ ind p n ≤ twistedIndexGrading ℳ ind q n :=
  inf_le_inf_right _ (twistedIndexFiltration_mono ind hpq)

/-- A homogeneous filtration stage is contained in the corresponding total-degree piece. -/
theorem twistedIndexGrading_le_twistedTotalGrading (p n : ℤ) :
    twistedIndexGrading ℳ ind p n ≤ twistedTotalGrading ℳ ind n :=
  inf_le_right

end IndexGrading

end IndexFiltration

section IndexExtend

variable (R : Type uR) (M : Type uM) {P : Type uP} [Semiring R] [AddCommMonoid M] [Module R M]
  (ind : P → ℤ) (p : ℤ)

/-- The extension by zero of a family indexed by the generators of index `p` to all generators. -/
noncomputable def indexExtend : ({x : P // ind x = p} → M) →ₗ[R] (P → M) :=
  Function.ExtendByZero.linearMap R M (Subtype.val : {x : P // ind x = p} → P)

variable {R M ind p}

/-- The extension by zero takes the given value at a generator of index `p`. -/
@[simp]
theorem indexExtend_apply_of_eq (f : {x : P // ind x = p} → M) {x : P} (hx : ind x = p) :
    indexExtend R M ind p f x = f ⟨x, hx⟩ :=
  Subtype.val_injective.extend_apply f 0 ⟨x, hx⟩

/-- The extension by zero vanishes at a generator of index different from `p`. -/
@[simp]
theorem indexExtend_apply_of_ne (f : {x : P // ind x = p} → M) {x : P} (hx : ind x ≠ p) :
    indexExtend R M ind p f x = 0 :=
  Function.extend_apply' _ _ _ fun ⟨y, hy⟩ ↦ hx (hy ▸ y.property)

/-- Restricting a family extended by zero recovers the family. -/
@[simp]
theorem funLeft_indexExtend (f : {x : P // ind x = p} → M) :
    LinearMap.funLeft R M (Subtype.val : {x : P // ind x = p} → P) (indexExtend R M ind p f) =
      f := by
  rw [indexExtend]
  exact Function.ExtendByZero.funLeft_linearMap R Subtype.val_injective f

/-- A sum over all generators of terms that vanish where the family vanishes only sees the
generators of index `p` when the family is extended by zero from them. -/
theorem sum_indexExtend [Fintype P] {N : Type*} [AddCommMonoid N] (F : P → M → N)
    (hF : ∀ x, F x 0 = 0) (f : {x : P // ind x = p} → M) :
    ∑ x, F x (indexExtend R M ind p f x) = ∑ x : {x : P // ind x = p}, F x (f x) := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x ↦ ind x = p),
    Fintype.sum_eq_zero (fun x : {x : P // ¬ind x = p} ↦ _)
      fun x ↦ by rw [indexExtend_apply_of_ne f x.property, hF], add_zero]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [indexExtend_apply_of_eq f x.property]

/-- A family extended by zero from the generators of index `p` lies in the `p`-th piece of the
index filtration. -/
theorem indexExtend_mem_twistedIndexFiltration (f : {x : P // ind x = p} → M) :
    indexExtend R M ind p f ∈ twistedIndexFiltration (R := R) ind p :=
  (mem_twistedIndexFiltration_iff _).2 fun _ hx ↦ indexExtend_apply_of_ne f hx.ne'

/-- A family of total degree `n` on the generators of index `p`, extended by zero, has total
degree `n`. -/
theorem indexExtend_mem_twistedTotalGrading {ℳ : ℤ → Submodule R M} {n : ℤ}
    {f : {x : P // ind x = p} → M}
    (hf : f ∈ twistedTotalGrading ℳ (fun x : {x : P // ind x = p} ↦ ind x) n) :
    indexExtend R M ind p f ∈ twistedTotalGrading ℳ ind n := by
  -- `indexExtend` is extension by zero along `Subtype.val`, and the subtype of the set
  -- `{x | ind x = p}` is definitionally `{x : P // ind x = p}`.
  unfold indexExtend
  exact extendByZero_mem_twistedTotalGrading (S := {x | ind x = p}) hf

/-- **Families on the generators of one index as chains of one total degree.** For coefficients
concentrated in degree zero, the chains of total degree `n` for the grading `ind'` are the
families supported on the generators sitting in degree `n`. When these are the generators of
index `p` for `ind`, extension by zero identifies the families indexed by them with the chains of
total degree `n`; the inverse restricts a chain to them. -/
noncomputable def indexExtendEquivTwistedTotalGrading {ind' : P → ℤ} {n : ℤ}
    (h : ∀ x, ind x = p ↔ n + ind' x = 0) :
    ({x : P // ind x = p} → M) ≃ₗ[R] twistedTotalGrading (trivialGrading R M) ind' n :=
  LinearEquiv.ofLinearMap
    (LinearMap.codRestrict _ (indexExtend R M ind p) fun g ↦
      mem_twistedTotalGrading_iff.2 fun x ↦ (mem_trivialGrading_iff R M).2 <| by
        by_cases hx : ind x = p
        · exact Or.inl ((h x).1 hx)
        · exact Or.inr (indexExtend_apply_of_ne g hx))
    (LinearMap.funLeft R M (Subtype.val : {x : P // ind x = p} → P) ∘ₗ Submodule.subtype _)
    (LinearMap.ext fun g ↦ Subtype.ext <| funext fun x ↦ by
      rw [LinearMap.comp_apply, LinearMap.codRestrict_apply, LinearMap.id_apply]
      by_cases hx : ind x = p
      · exact indexExtend_apply_of_eq _ hx
      · rw [indexExtend_apply_of_ne _ hx]
        rcases (mem_trivialGrading_iff R M).1 (mem_twistedTotalGrading_iff.1 g.property x) with
          hn | hg
        · exact (hx ((h x).2 hn)).elim
        · exact hg.symm)
    (LinearMap.ext fun g ↦ funLeft_indexExtend (R := R) g)

/-- The identification of the families on the generators of index `p` with the chains of total
degree `n` is extension by zero. -/
@[simp]
theorem coe_indexExtendEquivTwistedTotalGrading_apply {ind' : P → ℤ} {n : ℤ}
    (h : ∀ x, ind x = p ↔ n + ind' x = 0) (g : {x : P // ind x = p} → M) :
    (indexExtendEquivTwistedTotalGrading (R := R) h g : P → M) = indexExtend R M ind p g :=
  (rfl)

/-- The inverse of the identification of the families on the generators of index `p` with the
chains of total degree `n` restricts a chain to the generators of index `p`. -/
@[simp]
theorem indexExtendEquivTwistedTotalGrading_symm_apply {ind' : P → ℤ} {n : ℤ}
    (h : ∀ x, ind x = p ↔ n + ind' x = 0)
    (g : twistedTotalGrading (trivialGrading R M) ind' n) (x : {x : P // ind x = p}) :
    (indexExtendEquivTwistedTotalGrading (R := R) h).symm g x = (g : P → M) x :=
  (rfl)

end IndexExtend

section Differential

variable {R : Type uR} {A : Type uA} {M : Type uM} {P : Type uP}
  [CommRing R] [Semiring A] [AddCommMonoid M] [Module R M]
  [Module Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M] [Fintype P]
  {ind : P → ℤ} {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  (m : P → P → A) (hm : ∀ x y, ind x ≤ ind y → m x y = 0)

include hm

omit [SMulCommClass R Aᵐᵒᵖ M] in
/-- Every twisting contribution from `F_p` vanishes at a generator of index at least `p`. -/
theorem twistingSum_eq_zero_of_mem_twistedIndexFiltration {p : ℤ} {f : P → M}
    (hf : f ∈ twistedIndexFiltration (R := R) (M := M) ind p)
    {y : P} (hy : p ≤ ind y) :
    (∑ x, op (m x y) • (InternalGrading.ofDecomposition ℳ).koszulTwist 1 (f x)) = 0 := by
  rw [mem_twistedIndexFiltration_iff] at hf
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : p < ind x
  · simp [hf x hx]
  · rw [hm x y (by omega)]
    simp

variable (dM : M →ₗ[R] M)

/-- One-sidedness makes the twisted differential preserve every index-filtration stage. -/
theorem twistedDifferential_mem_twistedIndexFiltration {p : ℤ} {f : P → M}
    (hf : f ∈ twistedIndexFiltration (R := R) (M := M) ind p) :
    twistedDifferential m ℳ dM f ∈ twistedIndexFiltration (R := R) (M := M) ind p := by
  rw [mem_twistedIndexFiltration_iff]
  intro y hy
  rw [twistedDifferential_apply,
    twistingSum_eq_zero_of_mem_twistedIndexFiltration m hm hf hy.le,
    (mem_twistedIndexFiltration_iff (R := R) ind).mp hf y hy, map_zero, zero_add]

/-- At every index at least `p`, the differential of an element of `F_p` is its coefficient
differential. Every twisting contribution has strictly smaller generator index. -/
theorem twistedDifferential_apply_of_mem_twistedIndexFiltration
    {p : ℤ} {f : P → M} (hf : f ∈ twistedIndexFiltration (R := R) (M := M) ind p)
    {y : P} (hy : p ≤ ind y) : twistedDifferential m ℳ dM f y = dM (f y) := by
  rw [twistedDifferential_apply,
    twistingSum_eq_zero_of_mem_twistedIndexFiltration m hm hf hy, add_zero]

/-- Restriction to generators of index `p` intertwines the differential on `F_p` with the
coefficient differential, which is the twisted differential of the zero cocycle. -/
theorem twistedDifferential_funLeft_val {p : ℤ} {f : P → M}
    (hf : ∀ x, p < ind x → f x = 0) :
    twistedDifferential (0 : {x // ind x = p} → {x // ind x = p} → A) ℳ dM
        (LinearMap.funLeft R M Subtype.val f) =
      LinearMap.funLeft R M Subtype.val (twistedDifferential m ℳ dM f) := by
  funext y
  rw [LinearMap.funLeft_apply, twistedDifferential_apply_of_mem_twistedIndexFiltration m hm dM
    ((mem_twistedIndexFiltration_iff ind).mpr hf) y.property.ge]
  simp

end Differential

section DifferentialBelowTop

variable {R : Type uR} {A : Type uA} {M : Type uM} {P : Type uP}
  [CommRing R] [Semiring A] [AddCommGroup M] [Module R M]
  [Module Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M] [Fintype P]
  {ind : P → ℤ} {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  (m : P → P → A) (hm : ∀ x y, ind x ≤ ind y → m x y = 0) (dM : M →ₗ[R] M)

include hm in
/-- Just below the top index `q + 1` of a vector `f` of total degree `n`, the twisted differential
at `y` is the coefficient differential of `f y` plus twisting terms involving only the generators
of index `q + 1`, with the Koszul sign of their degree `n + (q + 1)` in `ℳ`. -/
theorem twistedDifferential_apply_eq_add_sum_of_forall_lt_eq_zero {n q : ℤ} {f : P → M}
    (hfn : f ∈ twistedTotalGrading ℳ ind n) (hf : ∀ x, q + 1 < ind x → f x = 0) {y : P}
    (hy : ind y = q) :
    twistedDifferential m ℳ dM f y =
      dM (f y) + ∑ x : {x // ind x = q + 1}, (n + (q + 1)).negOnePow • (op (m x y) • f x) := by
  rw [twistedDifferential_apply, Finset.sum_congr_set {x | ind x = q + 1} _
    (fun x ↦ op (m x y) • (InternalGrading.ofDecomposition ℳ).koszulTwist 1 (f x)) (fun _ _ ↦ rfl)
    fun x hx ↦ (lt_or_gt_of_ne hx).elim
      (fun hx ↦ by rw [hm x y (by omega), MulOpposite.op_zero, zero_smul])
      fun hx ↦ by rw [hf x hx, map_zero, smul_zero]]
  refine congrArg _ (Finset.sum_congr rfl fun x _ ↦ ?_)
  have hx := mem_twistedTotalGrading_iff.1 hfn x
  rw [x.property] at hx
  rw [koszulTwist_one_eq_negOnePow_smul (R := R) hx, smul_comm]

end DifferentialBelowTop

section AssociatedGraded

variable {R : Type uR} {M : Type uM} {P : Type uP}
  [Ring R] [AddCommGroup M] [Module R M] (ind : P → ℤ) (p : ℤ)

/-- The preceding filtration stage as a submodule of `F_p`. -/
def twistedIndexLower :
    Submodule R (twistedIndexFiltration (R := R) (M := M) ind p) :=
  (twistedIndexFiltration (R := R) (M := M) ind (p - 1)).comap
    (twistedIndexFiltration (R := R) (M := M) ind p).subtype

@[simp]
theorem mem_twistedIndexLower_iff
    {f : twistedIndexFiltration (R := R) (M := M) ind p} :
    f ∈ twistedIndexLower (R := R) (M := M) ind p ↔ ∀ x, p - 1 < ind x → f.val x = 0 := by
  simp [twistedIndexLower]

/-- Projection from `F_p` to the generators of index exactly `p`. -/
def twistedIndexProjection :
    twistedIndexFiltration (R := R) (M := M) ind p →ₗ[R] ({x : P // ind x = p} → M) :=
  (LinearMap.funLeft R M Subtype.val).comp (twistedIndexFiltration (R := R) (M := M) ind p).subtype

@[simp]
theorem twistedIndexProjection_apply
    (f : twistedIndexFiltration (R := R) (M := M) ind p) (x : {x : P // ind x = p}) :
    twistedIndexProjection (R := R) (M := M) ind p f x = f.val x.val :=
  (rfl)

/-- The kernel of projection to index `p` is exactly `F_{p-1}` inside `F_p`. -/
theorem ker_twistedIndexProjection :
    LinearMap.ker (twistedIndexProjection (R := R) (M := M) ind p) =
      twistedIndexLower (R := R) (M := M) ind p := by
  ext f
  rw [LinearMap.mem_ker, mem_twistedIndexLower_iff]
  constructor
  · intro hf x hx
    by_cases hxp : ind x = p
    · exact congrFun hf ⟨x, hxp⟩
    · exact (mem_twistedIndexFiltration_iff (R := R) ind).mp f.property x (by omega)
  · intro hf
    funext x
    exact hf x.val (by have := x.property; omega)

/-- Every family on the generators of index `p` is the projection of an element of `F_p`. -/
theorem twistedIndexProjection_surjective :
    Function.Surjective (twistedIndexProjection (R := R) (M := M) ind p) := by
  classical
  intro f
  refine ⟨⟨fun x ↦ if hx : ind x = p then f ⟨x, hx⟩ else 0, ?_⟩, ?_⟩
  · rw [mem_twistedIndexFiltration_iff]
    intro x hx
    simp only [dite_eq_right (ne_of_gt hx)]
  · funext x
    simp [x.property]

/-- The associated graded module `F_p / F_{p-1}` is the family of coefficient modules on
exactly the generators of index `p`. -/
noncomputable def twistedIndexGradedEquiv :
    (twistedIndexFiltration (R := R) (M := M) ind p ⧸
      twistedIndexLower (R := R) (M := M) ind p) ≃ₗ[R]
      ({x : P // ind x = p} → M) :=
  (Submodule.quotEquivOfEq _ _ (ker_twistedIndexProjection (R := R) (M := M) ind p).symm).trans
    ((twistedIndexProjection (R := R) (M := M) ind p).quotKerEquivOfSurjective
      (twistedIndexProjection_surjective (R := R) (M := M) ind p))

@[simp]
theorem twistedIndexGradedEquiv_mk
    (f : twistedIndexFiltration (R := R) (M := M) ind p) (x : {x : P // ind x = p}) :
    twistedIndexGradedEquiv (R := R) (M := M) ind p (Submodule.Quotient.mk f) x =
      f.val x.val := by
  simp [twistedIndexGradedEquiv]

end AssociatedGraded

section FilteredDifferential

variable {R : Type uR} {A : Type uA} {M : Type uM} {P : Type uP}
  [CommRing R] [Semiring A] [AddCommMonoid M] [Module R M]
  [Module Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M] [Fintype P]
  {ind : P → ℤ}
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  (m : P → P → A) (hm : ∀ x y, ind x ≤ ind y → m x y = 0)
  (dM : M →ₗ[R] M) (p : ℤ)

/-- The restriction of the twisted differential to `F_p`. -/
noncomputable def twistedIndexDifferential :
    twistedIndexFiltration (R := R) (M := M) ind p →ₗ[R]
      twistedIndexFiltration (R := R) (M := M) ind p :=
  (twistedDifferential m ℳ dM).restrict fun _ hf ↦
    twistedDifferential_mem_twistedIndexFiltration m hm dM hf

@[simp]
theorem twistedIndexDifferential_apply
    (f : twistedIndexFiltration (R := R) (M := M) ind p) :
    (twistedIndexDifferential (ℳ := ℳ) m hm dM p f : P → M) = twistedDifferential m ℳ dM f :=
  (rfl)

end FilteredDifferential

section AssociatedGradedDifferential

variable {R : Type uR} {A : Type uA} {M : Type uM} {P : Type uP}
  [CommRing R] [Semiring A] [AddCommGroup M] [Module R M]
  [Module Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M] [Fintype P]
  {ind : P → ℤ}
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  (m : P → P → A) (hm : ∀ x y, ind x ≤ ind y → m x y = 0)
  (dM : M →ₗ[R] M) (p : ℤ)

/-- The differential induced on `F_p / F_{p-1}` by the twisted differential. -/
noncomputable def twistedIndexGradedDifferential :
    (twistedIndexFiltration (R := R) (M := M) ind p ⧸
      twistedIndexLower (R := R) (M := M) ind p) →ₗ[R]
      (twistedIndexFiltration (R := R) (M := M) ind p ⧸
      twistedIndexLower (R := R) (M := M) ind p) :=
  (twistedIndexLower (R := R) (M := M) ind p).mapQ (twistedIndexLower (R := R) (M := M) ind p)
    (twistedIndexDifferential (ℳ := ℳ) m hm dM p) fun f hf ↦ by
      rw [Submodule.mem_comap, mem_twistedIndexLower_iff]
      rw [mem_twistedIndexLower_iff] at hf
      exact (mem_twistedIndexFiltration_iff (R := R) ind).mp
        (twistedDifferential_mem_twistedIndexFiltration m hm dM
          ((mem_twistedIndexFiltration_iff (R := R) ind).mpr hf))

/-- The quotient differential sends the class of `f` to the class of its twisted differential. -/
@[simp]
theorem twistedIndexGradedDifferential_mk
    (f : twistedIndexFiltration (R := R) (M := M) ind p) :
    twistedIndexGradedDifferential (ℳ := ℳ) m hm dM p (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (twistedIndexDifferential (ℳ := ℳ) m hm dM p f) := by
  rw [twistedIndexGradedDifferential, Submodule.mapQ_apply]

/-- Under the associated graded equivalence, the induced differential is the coefficient
differential on each generator of index exactly `p`. -/
@[simp]
theorem twistedIndexGradedEquiv_d
    (f : twistedIndexFiltration (R := R) (M := M) ind p ⧸
      twistedIndexLower (R := R) (M := M) ind p)
    (x : {x : P // ind x = p}) :
    twistedIndexGradedEquiv (R := R) (M := M) ind p
      (twistedIndexGradedDifferential (ℳ := ℳ) m hm dM p f) x =
      dM (twistedIndexGradedEquiv (R := R) (M := M) ind p f x) := by
  induction f using Submodule.Quotient.induction_on with
  | H f =>
    rw [twistedIndexGradedDifferential_mk, twistedIndexGradedEquiv_mk,
      twistedIndexGradedEquiv_mk]
    exact twistedDifferential_apply_of_mem_twistedIndexFiltration m hm dM f.property x.property.ge

/-- The induced associated graded differential squares to zero whenever the coefficient
differential does. -/
theorem twistedIndexGradedDifferential_sq_zero
    (hdM : ∀ x, dM (dM x) = 0)
    (f : twistedIndexFiltration (R := R) (M := M) ind p ⧸
      twistedIndexLower (R := R) (M := M) ind p) :
    twistedIndexGradedDifferential (ℳ := ℳ) m hm dM p
      (twistedIndexGradedDifferential (ℳ := ℳ) m hm dM p f) = 0 := by
  apply (twistedIndexGradedEquiv (R := R) (M := M) ind p).injective
  funext x
  rw [twistedIndexGradedEquiv_d, twistedIndexGradedEquiv_d, hdM]
  simp

end AssociatedGradedDifferential

section FilteredComplex

variable {R : Type uR} {A : Type uA} {M : Type uM} {P : Type uP}
  [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M] [Fintype P]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}
  {h : IsDGAlgebra 𝒜 d} {ind : P → ℤ}
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  (m : TwistingCocycle 𝒜 d P ind) {dM : M →ₗ[R] M} (hM : IsDGRightModule h ℳ dM)

omit [IsScalarTower R Aᵐᵒᵖ M] in
/-- The twisted differential carries the degree-`n` part of `F_p` into degree `n+1` in `F_p`. -/
theorem TwistingCocycle.twistedDifferential_mem_twistedIndexGrading
    (hdM : LinearMap.IsHomogeneous dM ℳ ℳ 1) {p n : ℤ} {f : P → M}
    (hf : f ∈ twistedIndexGrading ℳ ind p n) :
    twistedDifferential m.m ℳ dM f ∈ twistedIndexGrading ℳ ind p (n + 1) :=
  ⟨twistedDifferential_mem_twistedIndexFiltration m.m m.one_sided dM hf.1,
    m.twistedDifferential_mem_twistedTotalGrading dM hdM hf.2⟩

/-- The `p`th stage of the index filtration as a cochain complex of modules. -/
noncomputable def TwistingCocycle.twistedIndexCochainComplex (p : ℤ) :
    CochainComplex (ModuleCat.{max uP uM} R) ℤ :=
  gradedCochainComplex (twistedIndexGrading ℳ ind p) (twistedDifferential m.m ℳ dM)
    (LinearMap.isHomogeneous_def.mpr fun _ _ hf ↦
      m.twistedDifferential_mem_twistedIndexGrading hM.isHomogeneous hf)
    fun _ f ↦ m.twistedDifferential_sq_zero dM hM f

/-- The degree terms of the filtered complex are the intersections of filtration and grading. -/
@[simp]
theorem TwistingCocycle.twistedIndexCochainComplex_X (p n : ℤ) :
    (m.twistedIndexCochainComplex hM p).X n = ModuleCat.of R (twistedIndexGrading ℳ ind p n) := by
  rw [TwistingCocycle.twistedIndexCochainComplex]
  exact gradedCochainComplex_X n

/-- Identify a term of the filtered complex with the intersection of index and total degree. -/
noncomputable def TwistingCocycle.twistedIndexCochainComplexXEquiv (p n : ℤ) :
    (m.twistedIndexCochainComplex hM p).X n ≃ₗ[R] twistedIndexGrading ℳ ind p n :=
  gradedCochainComplexXEquiv n

/-- The filtered cochain differential acts by the ambient twisted differential. -/
theorem TwistingCocycle.twistedIndexCochainComplexXEquiv_d (p n : ℤ)
    (f : (m.twistedIndexCochainComplex hM p).X n) :
    (m.twistedIndexCochainComplexXEquiv hM p (n + 1)
      (((m.twistedIndexCochainComplex hM p).d n (n + 1)).hom f) : P → M) =
      twistedDifferential m.m ℳ dM (m.twistedIndexCochainComplexXEquiv hM p n f) := by
  unfold TwistingCocycle.twistedIndexCochainComplexXEquiv
  exact gradedCochainComplexXEquiv_d n f

/-- The canonical cochain inclusion of a filtration stage into a later stage. -/
noncomputable def TwistingCocycle.twistedIndexCochainComplexMap {p q : ℤ} (hpq : p ≤ q) :
    m.twistedIndexCochainComplex hM p ⟶ m.twistedIndexCochainComplex hM q :=
  gradedCochainComplexInclusion (fun _ ↦ twistedIndexGrading_mono hpq)

/-- The transition map is inclusion on the underlying homogeneous functions. -/
@[simp]
theorem TwistingCocycle.twistedIndexCochainComplexMap_apply {p q : ℤ} (hpq : p ≤ q)
    (n : ℤ) (f : (m.twistedIndexCochainComplex hM p).X n) :
    (m.twistedIndexCochainComplexXEquiv hM q n
      (((m.twistedIndexCochainComplexMap hM hpq).f n).hom f) : P → M) =
      m.twistedIndexCochainComplexXEquiv hM p n f := by
  exact gradedCochainComplexInclusion_apply (fun _ ↦ twistedIndexGrading_mono hpq) n f

/-- The inclusion `F_p ⟶ F_q` is injective in each degree. -/
theorem TwistingCocycle.injective_twistedIndexCochainComplexMap_f {p q : ℤ} (hpq : p ≤ q) (n : ℤ) :
    Function.Injective ((m.twistedIndexCochainComplexMap hM hpq).f n) :=
  injective_gradedCochainComplexInclusion_f _ n

/-- The canonical inclusion of an index-filtration stage into the twisted complex. -/
noncomputable def TwistingCocycle.twistedIndexCochainComplexι (p : ℤ) :
    m.twistedIndexCochainComplex hM p ⟶ m.twistedCochainComplex dM hM :=
  gradedCochainComplexInclusion (twistedIndexGrading_le_twistedTotalGrading p)

/-- The stage inclusion preserves the underlying homogeneous function. -/
@[simp]
theorem TwistingCocycle.twistedIndexCochainComplexι_apply (p n : ℤ)
    (f : (m.twistedIndexCochainComplex hM p).X n) :
    (twistedCochainComplexXEquiv m.mem_graded m.twisting hM n
      (((m.twistedIndexCochainComplexι hM p).f n).hom f) : P → M) =
      m.twistedIndexCochainComplexXEquiv hM p n f := by
  exact gradedCochainComplexInclusion_apply (twistedIndexGrading_le_twistedTotalGrading p) n f

/-- Each filtration stage embeds as a subcomplex of the twisted complex. -/
instance TwistingCocycle.mono_twistedIndexCochainComplexι (p : ℤ) :
    Mono (m.twistedIndexCochainComplexι hM p) :=
  mono_gradedCochainComplexInclusion _

/-- Transition maps commute with the inclusions into the twisted complex. -/
@[reassoc (attr := simp)]
theorem TwistingCocycle.twistedIndexCochainComplexMap_ι {p q : ℤ} (hpq : p ≤ q) :
    m.twistedIndexCochainComplexMap hM hpq ≫ m.twistedIndexCochainComplexι hM q =
      m.twistedIndexCochainComplexι hM p :=
  gradedCochainComplexInclusion_comp _ _

/-- The transition map from a filtration stage to itself is the identity. -/
@[simp]
theorem TwistingCocycle.twistedIndexCochainComplexMap_id (p : ℤ) :
    m.twistedIndexCochainComplexMap hM (p := p) le_rfl =
      𝟙 (m.twistedIndexCochainComplex hM p) :=
  gradedCochainComplexInclusion_refl

/-- The transition maps of the index filtration compose. -/
@[reassoc (attr := simp)]
theorem TwistingCocycle.twistedIndexCochainComplexMap_comp {p q r : ℤ}
    (hpq : p ≤ q) (hqr : q ≤ r) :
    m.twistedIndexCochainComplexMap hM hpq ≫ m.twistedIndexCochainComplexMap hM hqr =
      m.twistedIndexCochainComplexMap hM (hpq.trans hqr) :=
  gradedCochainComplexInclusion_comp _ _

/-- The index filtration as actual subobjects of the twisted cochain complex. -/
noncomputable def TwistingCocycle.twistedIndexSubobject (p : ℤ) :
    Subobject (m.twistedCochainComplex dM hM) :=
  Subobject.mk (m.twistedIndexCochainComplexι hM p)

/-- The filtration subobject is represented by the canonical stage inclusion. -/
@[simp]
theorem TwistingCocycle.twistedIndexSubobject_eq_mk (p : ℤ) :
    m.twistedIndexSubobject hM p = Subobject.mk (m.twistedIndexCochainComplexι hM p) := by
  rfl

/-- In degree `n`, the `p`-th filtration stage consists of the homogeneous families vanishing
on generators of index greater than `p`. -/
theorem TwistingCocycle.mem_range_twistedIndexSubobject_arrow_f_iff (p n : ℤ)
    (f : (m.twistedCochainComplex dM hM).X n) :
    f ∈ LinearMap.range ((m.twistedIndexSubobject hM p).arrow.f n).hom ↔
      ∀ x, p < ind x →
        (twistedCochainComplexXEquiv m.mem_graded m.twisting hM n f : P → M) x = 0 := by
  rw [m.twistedIndexSubobject_eq_mk, Subobject.range_mk_arrow_f_hom]
  exact (mem_range_gradedCochainComplexInclusion_f_iff _ n f).trans <|
    mem_twistedIndexGrading_iff.trans <| and_iff_left <| mem_twistedTotalGrading_iff.mp
      (twistedCochainComplexXEquiv m.mem_graded m.twisting hM n f).property

/-- The subobjects of the twisted complex form an increasing filtration. -/
theorem TwistingCocycle.twistedIndexSubobject_mono :
    Monotone (m.twistedIndexSubobject hM) := fun _ _ hpq ↦
  Subobject.mk_le_mk_of_comm (m.twistedIndexCochainComplexMap hM hpq)
    (m.twistedIndexCochainComplexMap_ι hM hpq)

/-- Above all generator indices the subobject filtration is the whole twisted complex. -/
theorem TwistingCocycle.twistedIndexSubobject_eq_top {p : ℤ} (hp : ∀ x, ind x ≤ p) :
    m.twistedIndexSubobject hM p = ⊤ := by
  have hs : ∀ n, Function.Surjective ((m.twistedIndexCochainComplexι hM p).f n) := by
    intro n f
    let g := twistedCochainComplexXEquiv m.mem_graded m.twisting hM n f
    have hg : (g : P → M) ∈ twistedIndexGrading ℳ ind p n := by
      refine ⟨?_, g.property⟩
      exact twistedIndexFiltration_eq_top (R := R) (M := M) ind hp ▸ Submodule.mem_top
    refine ⟨(m.twistedIndexCochainComplexXEquiv hM p n).symm ⟨g, hg⟩, ?_⟩
    apply (twistedCochainComplexXEquiv m.mem_graded m.twisting hM n).injective
    apply Subtype.ext
    rw [m.twistedIndexCochainComplexι_apply]
    simp only [LinearEquiv.apply_symm_apply]
    rfl
  let : ∀ n, IsIso ((m.twistedIndexCochainComplexι hM p).f n) := fun n ↦
    (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨(ModuleCat.mono_iff_injective _).mp inferInstance, hs n⟩
  have := HomologicalComplex.Hom.isIso_of_components (m.twistedIndexCochainComplexι hM p)
  exact Subobject.mk_eq_top_of_isIso _

/-- Above all generator indices the stage inclusion is an isomorphism onto the twisted complex. -/
theorem TwistingCocycle.isIso_twistedIndexCochainComplexι {p : ℤ} (hp : ∀ x, ind x ≤ p) :
    IsIso (m.twistedIndexCochainComplexι hM p) :=
  (Subobject.isIso_iff_mk_eq_top _).2 (m.twistedIndexSubobject_eq_top hM hp)

/-- Below all generator indices the subobject filtration vanishes. -/
theorem TwistingCocycle.twistedIndexSubobject_eq_bot {p : ℤ} (hp : ∀ x, p < ind x) :
    m.twistedIndexSubobject hM p = ⊥ := by
  apply Subobject.mk_eq_bot_iff_zero.mpr
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  apply (twistedCochainComplexXEquiv m.mem_graded m.twisting hM n).injective
  apply Subtype.ext
  simp only [HomologicalComplex.zero_f, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero,
    Submodule.coe_zero, m.twistedIndexCochainComplexι_apply]
  funext x
  exact (mem_twistedIndexFiltration_iff (R := R) ind).mp
    (m.twistedIndexCochainComplexXEquiv hM p n f).property.1 x (hp x)

/-- For coefficients concentrated in cohomological degrees `≥ k₀`, the stage `F_p` of the index
filtration vanishes in each degree `k` with `k + p < k₀`: the component of an element of degree `k`
at a generator `x` lies in `ℳ (k + ind x)`, and it vanishes unless `ind x ≤ p`. -/
theorem TwistingCocycle.isZero_twistedIndexCochainComplex_X {k₀ : ℤ}
    (hℳ : ∀ k, k < k₀ → ℳ k = ⊥) {p k : ℤ} (hpk : k + p < k₀) :
    IsZero ((m.twistedIndexCochainComplex hM p).X k) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  refine ⟨fun f g ↦ (m.twistedIndexCochainComplexXEquiv hM p k).injective
    (Subtype.ext (funext fun x ↦ ?_))⟩
  have hf := mem_twistedIndexGrading_iff.mp (m.twistedIndexCochainComplexXEquiv hM p k f).property
  have hg := mem_twistedIndexGrading_iff.mp (m.twistedIndexCochainComplexXEquiv hM p k g).property
  rcases lt_or_ge p (ind x) with hx | hx
  · rw [hf.1 x hx, hg.1 x hx]
  · have hfx := hf.2 x
    have hgx := hg.2 x
    rw [hℳ _ (by omega), Submodule.mem_bot] at hfx hgx
    rw [hfx, hgx]

/-- For coefficients concentrated in cohomological degrees `≥ k₀`, the subobject `F_p` of the
index filtration vanishes in each degree `k` with `k + p < k₀`. -/
theorem TwistingCocycle.isZero_twistedIndexSubobject_X {k₀ : ℤ} (hℳ : ∀ k, k < k₀ → ℳ k = ⊥)
    {p k : ℤ} (hpk : k + p < k₀) :
    IsZero ((m.twistedIndexSubobject hM p : CochainComplex (ModuleCat.{max uP uM} R) ℤ).X k) := by
  rw [m.twistedIndexSubobject_eq_mk]
  exact (m.isZero_twistedIndexCochainComplex_X hM hℳ hpk).of_iso
    ((HomologicalComplex.eval _ _ k).mapIso (Subobject.underlyingIso _))

/-- The actual subcomplex filtration is bounded below and exhaustive for finite generators. -/
theorem TwistingCocycle.twistedIndexSubobject_bounded :
    ∃ a b : ℤ, m.twistedIndexSubobject hM a = ⊥ ∧ m.twistedIndexSubobject hM b = ⊤ := by
  obtain ⟨a, ha⟩ := Finite.exists_ge ind
  obtain ⟨b, hb⟩ := Finite.exists_le ind
  exact ⟨a - 1, b, m.twistedIndexSubobject_eq_bot hM
    (fun x ↦ lt_of_lt_of_le (by omega) (ha x)), m.twistedIndexSubobject_eq_top hM hb⟩

/-- **The index filtration is exhaustive**: every element of the twisted complex lies in some
stage. -/
theorem TwistingCocycle.exists_mem_range_twistedIndexSubobject_arrow_f (n : ℤ)
    (f : (m.twistedCochainComplex dM hM).X n) :
    ∃ i, f ∈ LinearMap.range ((m.twistedIndexSubobject hM i).arrow.f n).hom := by
  obtain ⟨b, hb⟩ := Finite.exists_le ind
  exact ⟨b, (m.mem_range_twistedIndexSubobject_arrow_f_iff hM b n f).2
    fun x hx ↦ absurd (hb x) (not_le.2 hx)⟩

namespace TwistingCocycle

variable (dM)

/-! ### The graded pieces of the index filtration -/

/-- The restriction `F_p ⟶ ℳ ⊗ ⟨P_p⟩` from the `p`th step of the index filtration to the twisted
complex of the zero cocycle on the generators `P_p` of index `p`. -/
noncomputable def twistedIndexCochainComplexProj (p : ℤ) :
    m.twistedIndexCochainComplex hM p ⟶
      (0 : TwistingCocycle 𝒜 d {x // ind x = p} fun x ↦ ind x).twistedCochainComplex dM hM where
  f n := ModuleCat.ofHom
    ((twistedCochainComplexXEquiv (TwistingCocycle.mem_graded 0) (TwistingCocycle.twisting 0) hM
        n).symm.toLinearMap ∘ₗ
      ((LinearMap.funLeft R M Subtype.val).restrict fun f hf ↦ by
        rw [mem_twistedTotalGrading_iff]
        exact fun x ↦ (mem_twistedTotalGrading_iff.mp
          (twistedIndexGrading_le_twistedTotalGrading p n hf)) x) ∘ₗ
        (m.twistedIndexCochainComplexXEquiv hM p n).toLinearMap)
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    refine ModuleCat.hom_ext (LinearMap.ext fun f ↦
      (twistedCochainComplexXEquiv (TwistingCocycle.mem_graded 0) (TwistingCocycle.twisting 0) hM
        (i + 1)).injective (Subtype.ext ?_))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      twistedCochainComplexXEquiv_d, twistedIndexCochainComplexXEquiv_d,
          LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, LinearMap.restrict_apply]
    exact twistedDifferential_funLeft_val m.m m.one_sided dM
      (mem_twistedIndexGrading_iff.mp (m.twistedIndexCochainComplexXEquiv hM p i f).property).1

@[simp]
theorem twistedIndexCochainComplexProj_f_apply (p n : ℤ)
    (f : (m.twistedIndexCochainComplex hM p).X n) :
    (twistedCochainComplexXEquiv (TwistingCocycle.mem_graded 0) (TwistingCocycle.twisting 0) hM n
        (((m.twistedIndexCochainComplexProj dM hM p).f n).hom f) : {x // ind x = p} → M) =
      LinearMap.funLeft R M Subtype.val (m.twistedIndexCochainComplexXEquiv hM p n f) := by
  simp [twistedIndexCochainComplexProj]

@[reassoc (attr := simp)]
theorem twistedIndexMap_comp_proj (p : ℤ) :
    m.twistedIndexCochainComplexMap hM (Int.le_add_one le_rfl) ≫
      m.twistedIndexCochainComplexProj dM hM (p + 1) = 0 := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun f ↦
    (twistedCochainComplexXEquiv (TwistingCocycle.mem_graded 0) (TwistingCocycle.twisting 0)
      hM n).injective (Subtype.ext ?_))
  funext x
  simpa using (mem_twistedIndexGrading_iff.mp
    (m.twistedIndexCochainComplexXEquiv hM p n f).property).1 x (x.property.symm ▸ lt_add_one p)

/-- The short complex `F_p ⟶ F_{p+1} ⟶ ℳ ⊗ ⟨P_{p+1}⟩` of the index filtration, whose second map
restricts to the generators of index `p + 1`. -/
noncomputable def twistedIndexShortComplex (p : ℤ) :
    ShortComplex (CochainComplex (ModuleCat.{max uP uM} R) ℤ) :=
  ShortComplex.mk (m.twistedIndexCochainComplexMap hM (Int.le_add_one le_rfl))
    (m.twistedIndexCochainComplexProj dM hM (p + 1))
    (m.twistedIndexMap_comp_proj dM hM p)

@[simp]
theorem twistedIndexShortComplex_X₁ (p : ℤ) :
    (m.twistedIndexShortComplex dM hM p).X₁ = m.twistedIndexCochainComplex hM p := by
  rw [twistedIndexShortComplex]

@[simp]
theorem twistedIndexShortComplex_X₂ (p : ℤ) :
    (m.twistedIndexShortComplex dM hM p).X₂ = m.twistedIndexCochainComplex hM (p + 1) := by
  rw [twistedIndexShortComplex]

@[simp]
theorem twistedIndexShortComplex_X₃ (p : ℤ) :
    (m.twistedIndexShortComplex dM hM p).X₃ =
      (0 : TwistingCocycle 𝒜 d {x // ind x = p + 1} fun x ↦ ind x).twistedCochainComplex dM hM := by
  rw [twistedIndexShortComplex]

/-- `twistedIndexShortComplex` is the short complex of the inclusion `F_p ⟶ F_{p+1}` and the
restriction to the generators of index `p + 1`. Its body is not exposed, so other modules need
this lemma. -/
theorem twistedIndexShortComplex_def (p : ℤ) :
    m.twistedIndexShortComplex dM hM p =
      ShortComplex.mk (m.twistedIndexCochainComplexMap hM (Int.le_add_one le_rfl))
        (m.twistedIndexCochainComplexProj dM hM (p + 1)) (m.twistedIndexMap_comp_proj dM hM p) :=
  (rfl)

/-- The first map in `twistedIndexShortComplex` is the inclusion `F_p ⟶ F_{p+1}`. -/
@[simp]
theorem twistedIndexShortComplex_f (p : ℤ) :
    HEq (m.twistedIndexShortComplex dM hM p).f
      (m.twistedIndexCochainComplexMap hM (p := p) (q := p + 1)
        (Int.le_add_one le_rfl)) := by
  unfold twistedIndexShortComplex
  rfl

/-- The second map in `twistedIndexShortComplex` is restriction to the generators of index
`p + 1`. -/
@[simp]
theorem twistedIndexShortComplex_g (p : ℤ) :
    HEq (m.twistedIndexShortComplex dM hM p).g
      (m.twistedIndexCochainComplexProj dM hM (p + 1)) := by
  unfold twistedIndexShortComplex
  rfl

/-- The restriction `F_p ⟶ ℳ ⊗ ⟨P_p⟩` is surjective in each degree: a function on the generators
of index `p` extends by zero to a function supported on the generators of index at most `p`. -/
theorem surjective_twistedIndexCochainComplexProj_f (p n : ℤ) :
    Function.Surjective ((m.twistedIndexCochainComplexProj dM hM p).f n) := by
  intro g
  have hg := mem_twistedTotalGrading_iff.mp (twistedCochainComplexXEquiv
    (TwistingCocycle.mem_graded 0) (TwistingCocycle.twisting 0) hM n g).property
  have hf : (fun x ↦ if hx : ind x = p then
      (twistedCochainComplexXEquiv (TwistingCocycle.mem_graded 0) (TwistingCocycle.twisting 0) hM
        n g : {x // ind x = p} → M) ⟨x, hx⟩ else 0) ∈ twistedIndexGrading ℳ ind p n := by
    refine mem_twistedIndexGrading_iff.mpr
      ⟨fun x hx ↦ dite_eq_right_iff.mpr fun hx' ↦ absurd hx' hx.ne',
        fun x ↦ ?_⟩
    split_ifs with hx
    · exact hg ⟨x, hx⟩
    · exact zero_mem _
  refine ⟨(m.twistedIndexCochainComplexXEquiv hM p n).symm ⟨_, hf⟩,
    (twistedCochainComplexXEquiv (TwistingCocycle.mem_graded 0) (TwistingCocycle.twisting 0) hM
      n).injective (Subtype.ext ?_)⟩
  funext y
  simp [y.property]

/-- An element of `F_{p+1}` whose restriction to the generators of index `p + 1` vanishes comes
from `F_p`. -/
theorem exists_twistedIndexCochainComplexMap_f_eq (p n : ℤ)
    (g : (m.twistedIndexCochainComplex hM (p + 1)).X n)
    (hg : ((m.twistedIndexCochainComplexProj dM hM (p + 1)).f n) g = 0) :
    ∃ f, ((m.twistedIndexCochainComplexMap hM (Int.le_add_one le_rfl)).f n) f = g := by
  have hg' := congrArg (fun x ↦ (twistedCochainComplexXEquiv (TwistingCocycle.mem_graded 0)
    (TwistingCocycle.twisting 0) hM n x : {x // ind x = p + 1} → M)) hg
  simp only [twistedIndexCochainComplexProj_f_apply, map_zero, ZeroMemClass.coe_zero] at hg'
  have hmem :=
    mem_twistedIndexGrading_iff.mp (m.twistedIndexCochainComplexXEquiv hM (p + 1) n g).property
  have hp : (m.twistedIndexCochainComplexXEquiv hM (p + 1) n g : P → M) ∈
      twistedIndexGrading ℳ ind p n := by
    let g' : twistedIndexFiltration (R := R) (M := M) ind (p + 1) :=
      ⟨_, (mem_twistedIndexFiltration_iff ind).mpr hmem.1⟩
    have hker : g' ∈ LinearMap.ker (twistedIndexProjection (R := R) (M := M) ind (p + 1)) :=
      LinearMap.mem_ker.mpr hg'
    rw [ker_twistedIndexProjection] at hker
    have hfil : (g' : P → M) ∈ twistedIndexFiltration (R := R) (M := M) ind p := by
      simpa [twistedIndexLower] using hker
    exact mem_twistedIndexGrading_iff.mpr
      ⟨(mem_twistedIndexFiltration_iff ind).mp hfil, hmem.2⟩
  exact LinearMap.mem_range.mp ((mem_range_gradedCochainComplexInclusion_f_iff _ n g).mpr hp)

/-- **The graded pieces of the index filtration.** The sequence
`F_p ⟶ F_{p+1} ⟶ ℳ ⊗ ⟨P_{p+1}⟩` is short exact: the quotient `F_{p+1} / F_p` is the twisted complex
of the zero cocycle on the generators of index `p + 1`. -/
theorem twistedIndexShortComplex_shortExact (p : ℤ) :
    (m.twistedIndexShortComplex dM hM p).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
    ShortComplex.ShortExact.mk'
      ((ShortComplex.moduleCat_exact_iff _).mpr
        (m.exists_twistedIndexCochainComplexMap_f_eq dM hM p n))
      ((ModuleCat.mono_iff_injective _).mpr
        (m.injective_twistedIndexCochainComplexMap_f hM (Int.le_add_one le_rfl) n))
      ((ModuleCat.epi_iff_surjective _).mpr
        (m.surjective_twistedIndexCochainComplexProj_f dM hM (p + 1) n))

/-- Restriction to the generators of index `p + 1` is a cokernel of the inclusion
`F_p ⟶ F_{p+1}`. -/
noncomputable def twistedIndexCochainComplexProjIsCokernel (p : ℤ) :
    IsColimit (CokernelCofork.ofπ (m.twistedIndexCochainComplexProj dM hM (p + 1))
      (m.twistedIndexMap_comp_proj dM hM p)) :=
  (m.twistedIndexShortComplex_shortExact dM hM p).gIsCokernel

end TwistingCocycle

end FilteredComplex

end TauCeti
