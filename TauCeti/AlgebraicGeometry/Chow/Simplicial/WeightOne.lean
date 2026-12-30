/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.AlgebraicGeometry.Chow.PrincipalIntersection.PrincipalCycle
public import TauCeti.AlgebraicGeometry.Chow.Simplicial.Complex
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import TauCeti.Algebra.Homology.ModuleCat.HomologyOfDEqZero
import TauCeti.AlgebraicGeometry.AffineSpace.Functions
import TauCeti.AlgebraicGeometry.Chow.DivisorClass
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.AlgebraicTopology.DoldKan.ModuleCat
import TauCeti.GroupTheory.MonoidLocalization.GrothendieckGroup

/-!
# Bloch's cycle complex of a field in codimension one

Let `k` be a field. We compute the homology of Bloch's cycle complex of `Spec k` in codimension one,
that is, in dimension grading `-1`: it is the group of units `kˣ` in degree one, and zero in all
degrees at least two. This is the computation `CH¹(k, 1) = kˣ` and `CH¹(k, n) = 0` for `n ≥ 2` of
higher Chow groups.

The algebraic `n`-simplex over `k` is an affine space, so its ring of functions is factorial and its
units are the constants. A divisor on it is therefore a difference `div f - div g` of principal
cycles of nonzero functions. It determines the rational function `f / g` up to a nonzero constant,
but not `f` and `g` themselves, which can be multiplied by a common factor. It is face-admissible
exactly when `f` and `g` can be chosen without zeros at the vertices of the simplex. This gives two
facts.

* The quotient `f(j) / f(i)` of the values at two vertices depends only on the cycle `div f`. It
  defines the homomorphism `Chow.simplicialCyclesVertexRatio k i j` from the admissible cycles to
  `kˣ`, which is compatible with faces. For `n = 1` it vanishes on boundaries.
* If all faces of `div f - div g` are zero, and all its vertex ratios are trivial, then `f` and `g`
  can be scaled so that they agree on all faces. Then
  `AlgebraicGeometry.AffineSpace.exists_appTop_simplexMap_succAbove_zero_eq` extends the pair to a
  simplex of one dimension more, and the cycle is a boundary.

## Main declarations

* `Chow.simplexVertexEval`: the value of a function at a vertex;
* `Chow.simplexVertexUnits`: the monoid of functions without zeros at the vertices;
* `Chow.simplexDiv`: the principal cycle of such a function, a face-admissible cycle;
* `Chow.exists_simplexDiv_sub_simplexDiv_eq`: every admissible cycle of codimension one is a
  difference of these;
* `Chow.simplicialCyclesVertexRatio`: the vertex ratios of a cycle;
* `Chow.simplicialCycleComplex_exactAt_add_two`: the complex is exact in degrees at least two;
* `Chow.simplicialCycleComplexHomologyOneEquiv`: the homology in degree one is `kˣ`, by the vertex
  ratio (`Chow.simplicialCycleComplexHomologyOneEquiv_moduleCatKerHomologyClass`). The unit `c` is
  the class of the principal cycle of `t_0 + c t_1`
  (`Chow.simplicialCycleComplexHomologyOneEquiv_symm_ofMul`).

## References

* S. Bloch, *Algebraic cycles and higher K-theory*, Adv. Math. 61 (1986), 267–304, Theorem 6.1.
* C. Mazza, V. Voevodsky and C. Weibel, *Lecture notes on motivic cohomology*, Lecture 4 and
  Definition 17.1.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Order
open AlgebraicGeometry.AffineSpace

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable (k : Type u) [Field k] {m n : ℕ}

/-! ### Functions on the simplex over a field -/

/-- The value of a function on the algebraic `n`-simplex over `k` at the vertex `i`. -/
def simplexVertexEval (i : Fin (n + 1)) : Γ(𝔸(ULift.{u} (Fin n); Spec (.of k)), ⊤) →+* k :=
  ((simplexVertex (Spec (.of k)) i).appTop ≫ (Scheme.ΓSpecIso (.of k)).hom).hom

/-- The value at a vertex is the pullback along the vertex, as an element of `k`. -/
lemma simplexVertexEval_apply (i : Fin (n + 1)) (f : Γ(𝔸(ULift.{u} (Fin n); Spec (.of k)), ⊤)) :
    simplexVertexEval k i f =
      (Scheme.ΓSpecIso (.of k)).hom ((simplexVertex (Spec (.of k)) i).appTop f) :=
  (rfl)

/-- The pullback of `f` along the map of simplices induced by `φ` has the value of `f` at `φ i` at
the vertex `i`. -/
@[simp]
lemma simplexVertexEval_simplexMap_appTop (φ : Fin (m + 1) → Fin (n + 1)) (i : Fin (m + 1))
    (f : Γ(𝔸(ULift.{u} (Fin n); Spec (.of k)), ⊤)) :
    simplexVertexEval k i ((simplexMap _ φ).appTop f) = simplexVertexEval k (φ i) f := by
  rw [simplexVertexEval_apply, simplexVertexEval_apply, ← simplexVertex_comp_simplexMap i φ,
    Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

/-- The barycentric coordinate `t_j` is `1` at the vertex `j` and `0` at the others. -/
lemma simplexVertexEval_simplexCoord (i j : Fin (n + 1)) :
    simplexVertexEval k i (simplexCoord _ n j) = (Pi.single i 1 : Fin (n + 1) → k) j := by
  rw [simplexVertexEval_apply, simplexVertex_appTop_simplexCoord]
  obtain rfl | h := eq_or_ne j i <;> simp [*]

variable (n) in
/-- The constant functions on the algebraic `n`-simplex over `k`. -/
def simplexConst : k →+* Γ(𝔸(ULift.{u} (Fin n); Spec (.of k)), ⊤) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)).appTop).hom

/-- The constant function `c` is the pullback of `c` along the structure morphism. -/
lemma simplexConst_apply (c : k) : simplexConst k n c =
    (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)).appTop
      ((Scheme.ΓSpecIso (.of k)).inv c) :=
  (rfl)

/-- The value of a constant function is the constant. -/
@[simp]
lemma simplexVertexEval_simplexConst (i : Fin (n + 1)) (c : k) :
    simplexVertexEval k i (simplexConst k n c) = c := by
  have h : ((Scheme.ΓSpecIso (.of k)).inv ≫
      (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)).appTop) ≫
        (simplexVertex (Spec (.of k)) i).appTop ≫ (Scheme.ΓSpecIso (.of k)).hom = 𝟙 _ := by
    rw [Category.assoc, ← Scheme.Hom.comp_appTop_assoc, simplexVertex_over, Scheme.Hom.id_appTop,
      Category.id_comp, Iso.inv_hom_id]
  exact congr(($h).hom c)

/-- Constant functions pull back to constant functions. -/
@[simp]
lemma simplexMap_appTop_simplexConst (φ : Fin (m + 1) → Fin (n + 1)) (c : k) :
    (simplexMap _ φ).appTop (simplexConst k n c) = simplexConst k m c := by
  have h : ((Scheme.ΓSpecIso (.of k)).inv ≫
      (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)).appTop) ≫ (simplexMap _ φ).appTop =
        (Scheme.ΓSpecIso (.of k)).inv ≫
          (𝔸(ULift.{u} (Fin m); Spec (.of k)) ↘ Spec (.of k)).appTop := by
    rw [Category.assoc, ← Scheme.Hom.comp_appTop, comp_over]
  exact congr(($h).hom c)

/-- The units among the functions on the algebraic simplex over a field are constant. -/
lemma exists_simplexConst_eq_of_isUnit {f : Γ(𝔸(ULift.{u} (Fin n); Spec (.of k)), ⊤)}
    (hf : IsUnit f) : ∃ c : k, simplexConst k n c = f := by
  obtain ⟨c, -, hc⟩ := isUnit_appTop_iff.mp hf
  exact ⟨c, (simplexConst_apply k c).trans hc⟩

/-- The algebraic `n`-simplex over a field has dimension `n`. -/
lemma topologicalKrullDim_simplex :
    topologicalKrullDim 𝔸(ULift.{u} (Fin n); Spec (.of k)) = n := by
  rw [(SpecIso (ULift.{u} (Fin n)) (.of k)).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq,
    topologicalKrullDim_Spec_mvPolynomial, ringKrullDim_eq_zero_of_field]
  simp

/-- The generic point of the algebraic `n`-simplex over a field has dimension `n`. -/
lemma height_genericPoint_simplex :
    height (genericPoint 𝔸(ULift.{u} (Fin n); Spec (.of k))) = n := by
  have h := (genericPoint_spec 𝔸(ULift.{u} (Fin n); Spec (.of k))).height_eq_topologicalKrullDim
  rw [topologicalKrullDim_simplex] at h
  exact_mod_cast h

variable (n) in
/-- The monoid of functions on the algebraic `n`-simplex over `k` without zeros at the vertices. -/
def simplexVertexUnits : Submonoid Γ(𝔸(ULift.{u} (Fin n); Spec (.of k)), ⊤) :=
  ⨅ i, (IsUnit.submonoid k).comap (simplexVertexEval k i)

variable {k}

/-- A function is in `simplexVertexUnits k n` if its values at the vertices are not zero. -/
@[simp]
lemma mem_simplexVertexUnits_iff {f : Γ(𝔸(ULift.{u} (Fin n); Spec (.of k)), ⊤)} :
    f ∈ simplexVertexUnits k n ↔ ∀ i, simplexVertexEval k i f ≠ 0 := by
  simp [simplexVertexUnits, Submonoid.mem_iInf, IsUnit.mem_submonoid_iff]

/-- A function without zeros at the vertices is not zero. -/
lemma ne_zero_of_mem_simplexVertexUnits {f : Γ(𝔸(ULift.{u} (Fin n); Spec (.of k)), ⊤)}
    (hf : f ∈ simplexVertexUnits k n) : f ≠ 0 :=
  fun h ↦ mem_simplexVertexUnits_iff.mp hf 0 (by rw [h, map_zero])

/-- Pullbacks along maps of simplices preserve the functions without zeros at the vertices. -/
lemma simplexMap_appTop_mem_simplexVertexUnits (φ : Fin (m + 1) → Fin (n + 1))
    {f : Γ(𝔸(ULift.{u} (Fin n); Spec (.of k)), ⊤)} (hf : f ∈ simplexVertexUnits k n) :
    (simplexMap _ φ).appTop f ∈ simplexVertexUnits k m :=
  mem_simplexVertexUnits_iff.mpr fun i ↦ by
    simpa using mem_simplexVertexUnits_iff.mp hf (φ i)

/-! ### Admissible cycles of codimension one -/

/-- The principal cycle of a function without zeros at the vertices is face-admissible: the
restriction of the function to a face has no zeros at the vertices of the face, so that it is not
zero. -/
lemma principalCycle_mem_simplicialCycles {f : Γ(𝔸(ULift.{u} (Fin n); Spec (.of k)), ⊤)}
    (hf : f ∈ simplexVertexUnits k n) :
    principalCycle f ∈ simplicialCycles (Spec (.of k)) (-1) n := by
  classical
  refine mem_simplicialCycles_iff.mpr fun x hx ↦ mem_admissibleSimplexPoints_iff.mpr
    ⟨?_, isAdmissibleSimplexSupport_iff.mpr ?_⟩
  · rw [principalCycle_def] at hx
    refine mem_cyclesOfDimension_iff.mp (principalIntersection_mem_cyclesOfDimension k f
      (single_mem_cyclesOfDimension (mem_pointsOfDimension.mpr ⟨n, ?_, by omega⟩) 1)) hx
    exact height_genericPoint_simplex k
  · intro m φ y hy
    have hy' : y ∉ Scheme.basicOpen _ ((simplexMap _ φ).appTop f) := fun h ↦ by
      rw [← Scheme.preimage_basicOpen_top, Scheme.Hom.mem_preimage] at h
      exact support_principalCycle_subset f hx ((specializes_iff_mem_closure.mpr hy).mem_open
        (Scheme.basicOpen _ f).isOpen h)
    have h := height_lt_height_genericPoint_of_notMem_basicOpen k
      (ne_zero_of_mem_simplexVertexUnits (simplexMap_appTop_mem_simplexVertexUnits φ hf)) hy'
    rw [height_genericPoint_simplex] at h
    obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp h.ne_top
    rw [← hb] at h ⊢
    have hbm : b < m := by exact_mod_cast h
    exact ⟨b, le_rfl, by omega⟩

variable (k n) in
/-- The principal cycle of a function without zeros at the vertices of the algebraic `n`-simplex, as
a face-admissible cycle. It is additive on products of functions. -/
def simplexDiv : Additive (simplexVertexUnits k n) →+ simplicialCycles (Spec (.of k)) (-1) n where
  toFun f := ⟨principalCycle f.toMul.val, principalCycle_mem_simplicialCycles f.toMul.property⟩
  map_zero' := Subtype.ext (principalCycle_eq_zero_of_isUnit isUnit_one)
  map_add' f g := Subtype.ext (principalCycle_mul
    (ne_zero_of_mem_simplexVertexUnits f.toMul.property)
    (ne_zero_of_mem_simplexVertexUnits g.toMul.property))

/-- Forgetting admissibility, `simplexDiv` is the principal cycle. -/
@[simp]
lemma coe_simplexDiv (f : Additive (simplexVertexUnits k n)) :
    (simplexDiv k n f : AlgebraicCycle _ ℤ) = principalCycle f.toMul.val :=
  (rfl)

/-- The faces of a principal cycle are the principal cycles of the restrictions to the faces. -/
lemma simplicialFace_simplexDiv (i : Fin (n + 2)) (f : simplexVertexUnits k (n + 1)) :
    simplicialFace k (-1) i (simplexDiv k (n + 1) (.ofMul f)) =
      simplexDiv k n (.ofMul ⟨(simplexMap _ i.succAbove).appTop f.val,
        simplexMap_appTop_mem_simplexVertexUnits _ f.property⟩) := by
  apply Subtype.ext
  rw [coe_simplicialFace, coe_simplexDiv, coe_simplexDiv]
  refine principalRestriction_principalCycle k (ker_simplexMap_succAbove i) (fun h ↦ ?_)
    (ne_zero_of_mem_simplexVertexUnits (simplexMap_appTop_mem_simplexVertexUnits _ f.property))
  simpa [h] using simplexVertexEval_simplexCoord k i i

/-- An admissible codimension-one point does not pass through a vertex. -/
private lemma simplexVertexEval_ne_zero_of_isAdmissibleSimplexSupport
    {x : 𝔸(ULift.{u} (Fin n); Spec (.of k))}
    (hx : IsAdmissibleSimplexSupport (Spec (.of k)) (-1) n (closure {x}))
    {f : Γ(𝔸(ULift.{u} (Fin n); Spec (.of k)), ⊤)}
    (hf : ∀ y, y ∉ Scheme.basicOpen _ f ↔ x ⤳ y) (i : Fin (n + 1)) :
    simplexVertexEval k i f ≠ 0 := by
  intro h
  have h0 : (simplexVertex (Spec (.of k)) i).appTop f = 0 :=
    (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.injective (h.trans (map_zero _).symm)
  let p : Spec (.of k) := default
  have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  let φ : Fin (0 + 1) ↪o Fin (n + 1) := .ofStrictMono (fun _ ↦ i) (Subsingleton.strictMono _)
  have hφ : φ 0 = i := rfl
  obtain ⟨b, -, hb⟩ := isAdmissibleSimplexSupport_iff.mp hx φ (simplexVertex _ 0 p) <| by
    rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, simplexVertex_comp_simplexMap,
      ← specializes_iff_mem_closure, ← hf, hφ,
      ← Scheme.Hom.mem_preimage, Scheme.preimage_basicOpen_top, h0, Scheme.basicOpen_zero]
    exact id
  omega

/-- The homomorphism from the formal differences of functions to cycles defined by `simplexDiv`. -/
private def simplexDivLift :
    Algebra.GrothendieckAddGroup (Additive (simplexVertexUnits k n)) →+
      simplicialCycles (Spec (.of k)) (-1) n :=
  Algebra.GrothendieckAddGroup.lift (simplexDiv k n)

private lemma simplexDivLift_surjective :
    Function.Surjective (simplexDivLift (k := k) (n := n)) := by
  classical
  intro α
  rw [← AddMonoidHom.mem_range]
  obtain ⟨v, rfl⟩ := (simplicialCyclesEquivFinsupp (Spec (.of k)) (-1) n).symm.surjective α
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add v w hv hw => rw [map_add]; exact add_mem hv hw
  | single x m =>
    obtain ⟨hx, hx'⟩ := mem_admissibleSimplexPoints_iff.mp x.property
    obtain ⟨f, -, hf, hfx⟩ := exists_principalCycle_eq_single (x := x.val)
      ((coheight_eq_one_iff_mem_pointsOfDimension k (topologicalKrullDim_simplex k)).mpr
        (by rwa [sub_eq_neg_add]))
    have hm : Finsupp.single x m = m • Finsupp.single x (1 : ℤ) := by simp
    rw [hm, map_smul]
    refine zsmul_mem (AddMonoidHom.mem_range.mpr ⟨.of (.ofMul ⟨f, mem_simplexVertexUnits_iff.mpr
      (simplexVertexEval_ne_zero_of_isAdmissibleSimplexSupport hx' hfx)⟩), ?_⟩) m
    rw [simplexDivLift, Algebra.GrothendieckAddGroup.lift_of]
    ext y
    rw [simplicialCyclesEquivFinsupp_symm_apply, coe_simplexDiv, toMul_ofMul, hf,
      Function.locallyFinsuppWithin.single_apply, Finsupp.single_apply]
    simp [Subtype.ext_iff, eq_comm]

/-- **Admissible cycles of codimension one are principal.** Every face-admissible cycle of
codimension one on the algebraic simplex over a field is the difference of the principal cycles of
two functions without zeros at the vertices. -/
theorem exists_simplexDiv_sub_simplexDiv_eq (α : simplicialCycles (Spec (.of k)) (-1) n) :
    ∃ f g, simplexDiv k n f - simplexDiv k n g = α := by
  obtain ⟨x, rfl⟩ := simplexDivLift_surjective α
  exact ⟨_, _, (Algebra.GrothendieckAddGroup.lift_apply _ x).symm⟩

/-- Two functions without zeros at the vertices have the same principal cycle exactly when they
differ by a nonzero constant. -/
theorem simplexDiv_ofMul_eq_iff {f g : simplexVertexUnits k n} :
    simplexDiv k n (.ofMul f) = simplexDiv k n (.ofMul g) ↔
      ∃ c : k, c ≠ 0 ∧ simplexConst k n c * g.val = f.val := by
  rw [Subtype.ext_iff, coe_simplexDiv, coe_simplexDiv, toMul_ofMul, toMul_ofMul,
    eq_comm, principalCycle_eq_iff_associated
    (ne_zero_of_mem_simplexVertexUnits g.property) (ne_zero_of_mem_simplexVertexUnits f.property)]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨c, hc⟩ := exists_simplexConst_eq_of_isUnit k a.isUnit
    refine ⟨c, ?_, by rw [hc, mul_comm]; exact ha⟩
    rintro rfl
    exact a.ne_zero (hc.symm.trans (map_zero _))
  · rintro ⟨c, hc, h⟩
    exact ⟨((isUnit_iff_ne_zero.mpr hc).map (simplexConst k n)).unit, by
      rw [IsUnit.unit_spec, mul_comm]; exact h⟩

/-! ### Vertex ratios -/

variable (k) in
/-- The value at the vertex `i` of a function without zeros at the vertices, as a unit. -/
def simplexVertexValue (i : Fin (n + 1)) : simplexVertexUnits k n →* kˣ where
  toFun f := Units.mk0 _ (mem_simplexVertexUnits_iff.mp f.property i)
  map_one' := by ext; simp
  map_mul' f g := by ext; simp

/-- The unit `simplexVertexValue k i f` is the value of `f` at the vertex `i`. -/
@[simp]
lemma coe_simplexVertexValue (i : Fin (n + 1)) (f : simplexVertexUnits k n) :
    (simplexVertexValue k i f : k) = simplexVertexEval k i f.val :=
  (rfl)

/-- The quotient of the values of a function at the vertices `j` and `i`. -/
private def functionVertexRatio (i j : Fin (n + 1)) :
    Additive (simplexVertexUnits k n) →+ Additive kˣ :=
  (simplexVertexValue k j / simplexVertexValue k i).toAdditive

private lemma ker_simplexDivLift_le (i j : Fin (n + 1)) :
    (simplexDivLift (k := k) (n := n)).ker ≤
      (Algebra.GrothendieckAddGroup.lift (functionVertexRatio (k := k) i j)).ker := by
  intro x hx
  rw [AddMonoidHom.mem_ker, simplexDivLift, Algebra.GrothendieckAddGroup.lift_apply,
    sub_eq_zero] at hx
  rw [AddMonoidHom.mem_ker, Algebra.GrothendieckAddGroup.lift_apply, sub_eq_zero]
  generalize ((AddLocalization.addMonoidOf ⊤).sec x).1 = f at hx ⊢
  generalize (((AddLocalization.addMonoidOf ⊤).sec x).2 : Additive (simplexVertexUnits k n)) = g
    at hx ⊢
  obtain ⟨f, rfl⟩ := Additive.ofMul.surjective f
  obtain ⟨g, rfl⟩ := Additive.ofMul.surjective g
  obtain ⟨c, hc, h⟩ := simplexDiv_ofMul_eq_iff.mp hx
  apply Additive.toMul.injective
  ext
  simp only [functionVertexRatio, MonoidHom.toAdditive_apply_apply, toMul_ofMul,
    div_apply, Units.val_div_eq_div_val, coe_simplexVertexValue]
  rw [← h, map_mul, map_mul, simplexVertexEval_simplexConst, simplexVertexEval_simplexConst,
    mul_div_mul_left _ _ hc]

variable (k) in
/-- The **vertex ratio** of a face-admissible cycle of codimension one on the algebraic simplex over
`k`: the homomorphism with value `f(j) / f(i)` on the principal cycle of `f`
(`Chow.simplicialCyclesVertexRatio_simplexDiv`). -/
def simplicialCyclesVertexRatio (i j : Fin (n + 1)) :
    simplicialCycles (Spec (.of k)) (-1) n →+ Additive kˣ :=
  (simplexDivLift (k := k) (n := n)).liftOfRightInverse (Function.surjInv simplexDivLift_surjective)
    (Function.rightInverse_surjInv simplexDivLift_surjective)
    ⟨Algebra.GrothendieckAddGroup.lift (functionVertexRatio i j), ker_simplexDivLift_le i j⟩

/-- The vertex ratio of the principal cycle of `f` is `f(j) / f(i)`. -/
@[simp]
theorem simplicialCyclesVertexRatio_simplexDiv (i j : Fin (n + 1)) (f : simplexVertexUnits k n) :
    simplicialCyclesVertexRatio k i j (simplexDiv k n (.ofMul f)) =
      .ofMul (simplexVertexValue k j f / simplexVertexValue k i f) := by
  rw [← Algebra.GrothendieckAddGroup.lift_of (simplexDiv k n), ← simplexDivLift,
    simplicialCyclesVertexRatio, AddMonoidHom.liftOfRightInverse_comp_apply,
    Algebra.GrothendieckAddGroup.lift_of]
  rfl

/-- The cocycle identity for vertex ratios. -/
lemma simplicialCyclesVertexRatio_add (i j l : Fin (n + 1))
    (α : simplicialCycles (Spec (.of k)) (-1) n) :
    simplicialCyclesVertexRatio k i j α + simplicialCyclesVertexRatio k j l α =
      simplicialCyclesVertexRatio k i l α := by
  obtain ⟨f, g, rfl⟩ := exists_simplexDiv_sub_simplexDiv_eq α
  obtain ⟨f, rfl⟩ := Additive.ofMul.surjective f
  obtain ⟨g, rfl⟩ := Additive.ofMul.surjective g
  simp only [map_sub, simplicialCyclesVertexRatio_simplexDiv, ofMul_div]
  abel

/-- The vertex ratio of a vertex with itself is trivial. -/
@[simp]
lemma simplicialCyclesVertexRatio_self (i : Fin (n + 1))
    (α : simplicialCycles (Spec (.of k)) (-1) n) : simplicialCyclesVertexRatio k i i α = 0 := by
  simpa using simplicialCyclesVertexRatio_add i i i α

/-- The vertex ratios of a face of a cycle are the vertex ratios of the cycle at the vertices of the
face. -/
theorem simplicialCyclesVertexRatio_simplicialFace (i j : Fin (n + 1)) (l : Fin (n + 2))
    (α : simplicialCycles (Spec (.of k)) (-1) (n + 1)) :
    simplicialCyclesVertexRatio k i j (simplicialFace k (-1) l α) =
      simplicialCyclesVertexRatio k (l.succAbove i) (l.succAbove j) α := by
  have hv (i : Fin (n + 1)) (f : simplexVertexUnits k (n + 1)) :
      simplexVertexValue k i ⟨(simplexMap _ l.succAbove).appTop f.val,
        simplexMap_appTop_mem_simplexVertexUnits _ f.property⟩ =
          simplexVertexValue k (l.succAbove i) f := by
    ext; simp
  obtain ⟨f, g, rfl⟩ := exists_simplexDiv_sub_simplexDiv_eq α
  obtain ⟨f, rfl⟩ := Additive.ofMul.surjective f
  obtain ⟨g, rfl⟩ := Additive.ofMul.surjective g
  simp only [map_sub, simplicialFace_simplexDiv, simplicialCyclesVertexRatio_simplexDiv, hv]

/-! ### Cycles with zero faces -/

/-- If `f` and `g` agree on all faces of the simplex, then `div f - div g` is the first face of an
admissible cycle whose other faces are zero. -/
theorem exists_simplicialFace_eq_simplexDiv_sub {f g : simplexVertexUnits k (n + 1)}
    (h : ∀ i : Fin (n + 2), (simplexMap _ i.succAbove).appTop f.val =
      (simplexMap _ i.succAbove).appTop g.val) :
    ∃ β : simplicialCycles (Spec (.of k)) (-1) (n + 2),
      simplicialFace k (-1) 0 β = simplexDiv k _ (.ofMul f) - simplexDiv k _ (.ofMul g) ∧
        ∀ i : Fin (n + 2), simplicialFace k (-1) i.succ β = 0 := by
  obtain ⟨F, hF, hF'⟩ := exists_appTop_simplexMap_succAbove_zero_eq (f := f.val - g.val)
    fun i ↦ by rw [map_sub, h, sub_self]
  -- `G` is a degenerate extension of `g`, and `G + F` extends `f`.
  set G := (simplexMap (Spec (.of k)) (Fin.predAbove (0 : Fin (n + 2)))).appTop g.val with hG_def
  have hG : G ∈ simplexVertexUnits k (n + 2) :=
    simplexMap_appTop_mem_simplexVertexUnits _ g.property
  have hG0 : (simplexMap _ (0 : Fin (n + 3)).succAbove).appTop G = g.val := by
    have : Fin.predAbove (0 : Fin (n + 2)) ∘ (0 : Fin (n + 3)).succAbove = id :=
      funext fun l ↦ Fin.predAbove_succAbove 0 l
    rw [hG_def, simplexMap_appTop_simplexMap_appTop, this, simplexMap_id, Scheme.Hom.id_appTop,
      CommRingCat.id_apply]
  have hGF : G + F ∈ simplexVertexUnits k (n + 2) := by
    refine mem_simplexVertexUnits_iff.mpr fun j ↦ ?_
    -- Every vertex lies on a face other than the first one, and there `F` vanishes.
    obtain ⟨i, hi⟩ : ∃ i : Fin (n + 2), j ≠ i.succ := by
      by_cases hj : j = Fin.succ 0
      · exact ⟨1, by rw [hj]; exact (Fin.succ_injective _).ne Fin.zero_ne_one⟩
      · exact ⟨0, hj⟩
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hi
    rw [← simplexVertexEval_simplexMap_appTop, map_add, hF', add_zero,
      simplexVertexEval_simplexMap_appTop]
    exact mem_simplexVertexUnits_iff.mp hG _
  refine ⟨simplexDiv k _ (.ofMul ⟨_, hGF⟩) - simplexDiv k _ (.ofMul ⟨G, hG⟩), ?_, fun i ↦ ?_⟩
  · simp only [map_sub, simplicialFace_simplexDiv, map_add, hG0, hF, add_sub_cancel]
  · simp only [map_sub, simplicialFace_simplexDiv, map_add, hF', add_zero, sub_self]

/-- An admissible cycle of codimension one with zero faces and trivial vertex ratios is the first
face of an admissible cycle whose other faces are zero. -/
theorem exists_simplicialFace_eq_of_simplicialFace_eq_zero
    {α : simplicialCycles (Spec (.of k)) (-1) (n + 1)}
    (h : ∀ i, simplicialFace k (-1) i α = 0)
    (h' : ∀ i j, simplicialCyclesVertexRatio k i j α = 0) :
    ∃ β : simplicialCycles (Spec (.of k)) (-1) (n + 2),
      simplicialFace k (-1) 0 β = α ∧ ∀ i : Fin (n + 2), simplicialFace k (-1) i.succ β = 0 := by
  obtain ⟨f, g, rfl⟩ := exists_simplexDiv_sub_simplexDiv_eq α
  obtain ⟨f, rfl⟩ := Additive.ofMul.surjective f
  obtain ⟨g, rfl⟩ := Additive.ofMul.surjective g
  have hf := mem_simplexVertexUnits_iff.mp f.property
  have hg := mem_simplexVertexUnits_iff.mp g.property
  -- The quotient of the values of `f` and `g` is the same at all vertices.
  set c := simplexVertexEval k 0 f.val / simplexVertexEval k 0 g.val
  have hc : c ≠ 0 := div_ne_zero (hf 0) (hg 0)
  have hcv (j) : simplexVertexEval k j f.val = c * simplexVertexEval k j g.val := by
    have := h' 0 j
    rw [map_sub, sub_eq_zero, simplicialCyclesVertexRatio_simplexDiv,
      simplicialCyclesVertexRatio_simplexDiv] at this
    have := congr(($(Additive.ofMul.injective this) : kˣ).val)
    simp only [Units.val_div_eq_div_val, coe_simplexVertexValue] at this
    rw [div_eq_div_iff (hf 0) (hg 0)] at this
    rw [div_mul_eq_mul_div, eq_div_iff (hg 0), this, mul_comm]
  -- Replace `g` by `c * g`, which has the same principal cycle.
  let g' : simplexVertexUnits k (n + 1) := ⟨simplexConst k _ c * g.val,
    mem_simplexVertexUnits_iff.mpr fun i ↦ by simpa using ⟨hc, hg i⟩⟩
  rw [← simplexDiv_ofMul_eq_iff (f := g').mpr ⟨c, hc, rfl⟩]
  refine exists_simplicialFace_eq_simplexDiv_sub fun i ↦ ?_
  have := h i
  rw [map_sub, sub_eq_zero, simplicialFace_simplexDiv, simplicialFace_simplexDiv] at this
  obtain ⟨d, -, hd⟩ := simplexDiv_ofMul_eq_iff.mp this
  obtain rfl : d = c := by
    have := congr(simplexVertexEval k 0 $hd)
    simp only [map_mul, simplexVertexEval_simplexConst, simplexVertexEval_simplexMap_appTop,
      hcv] at this
    exact mul_right_cancel₀ (hg _) this
  exact hd.symm.trans (by rw [map_mul, simplexMap_appTop_simplexConst])

/-! ### The complex -/

/-- An admissible cycle of codimension one with zero faces and trivial vertex ratios is a
boundary. -/
theorem exists_simplicialCycleComplex_d_eq {α : simplicialCycles (Spec (.of k)) (-1) (n + 1)}
    (h : ∀ i, simplicialFace k (-1) i α = 0)
    (h' : ∀ i j, simplicialCyclesVertexRatio k i j α = 0) :
    ∃ β, (simplicialCycleComplex k (Spec (.of k)) (-1)).d (n + 2) (n + 1) β = α := by
  obtain ⟨β, h0, hs⟩ := exists_simplicialFace_eq_of_simplicialFace_eq_zero h h'
  refine ⟨β, (simplicialCycleComplex_d_apply k β).trans ?_⟩
  rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ ↦ by rw [hs, smul_zero], h0, Fin.val_zero,
    pow_zero, one_smul, add_zero]

/-- In dimension at least two, a cycle with zero faces has trivial vertex ratios, since any two
vertices lie on a common face. -/
private lemma simplicialCyclesVertexRatio_eq_zero_of_simplicialFace_eq_zero
    {α : simplicialCycles (Spec (.of k)) (-1) (n + 2)} (h : ∀ i, simplicialFace k (-1) i α = 0)
    (i j : Fin (n + 3)) : simplicialCyclesVertexRatio k i j α = 0 := by
  obtain ⟨l, hli, hlj⟩ : ∃ l : Fin (n + 3), i ≠ l ∧ j ≠ l := by
    by_contra! hl
    have h : (Finset.univ : Finset (Fin (n + 3))) ⊆ {i, j} := fun l _ ↦ by
      by_cases hi : i = l
      · exact hi ▸ Finset.mem_insert_self i _
      · exact hl l hi ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
    have := (Finset.card_le_card h).trans Finset.card_le_two
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hli
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hlj
  rw [← simplicialCyclesVertexRatio_simplicialFace, h, map_zero]

variable (k) in
/-- **Higher Chow groups of a field in codimension one.** Bloch's cycle complex of a field in
codimension one is exact in all degrees at least two. -/
theorem simplicialCycleComplex_exactAt_add_two (n : ℕ) :
    (simplicialCycleComplex k (Spec (.of k)) (-1)).ExactAt (n + 2) := by
  refine (SimplicialObject.alternatingFaceMapComplex_exactAt_succ_iff _).mpr fun α hα ↦ ?_
  have hα' (i) : simplicialFace k (-1) i α = 0 :=
    (simplicialCycleModule_δ_apply k i α).symm.trans (hα i)
  exact exists_simplicialCycleComplex_d_eq hα'
    (simplicialCyclesVertexRatio_eq_zero_of_simplicialFace_eq_zero hα')

/-- There are no cycles of dimension `-1` on the `0`-simplex. -/
private lemma simplicialCycles_neg_one_zero_eq_zero (α : simplicialCycles (Spec (.of k)) (-1) 0) :
    α = 0 :=
  Subtype.ext <| (AddSubgroup.mem_bot).mp <| by
    rw [← cyclesOfDimension_eq_bot_of_neg (X := 𝔸(ULift.{u} (Fin 0); Spec (.of k)))
      (k := -1) neg_one_lt_zero, ← simplicialCycles_zero]
    exact α.property

/-- The vertex ratio of a boundary is trivial, by the cocycle identity. -/
private lemma simplicialCyclesVertexRatio_sum_simplicialFace
    (β : simplicialCycles (Spec (.of k)) (-1) 2) :
    simplicialCyclesVertexRatio k 0 1
      (∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) • simplicialFace k (-1) i β) = 0 := by
  have h := simplicialCyclesVertexRatio_add 0 1 2 β
  have h0 : simplicialCyclesVertexRatio k 0 1 (simplicialFace k (-1) 0 β) =
      simplicialCyclesVertexRatio k 1 2 β := simplicialCyclesVertexRatio_simplicialFace 0 1 0 β
  have h1 : simplicialCyclesVertexRatio k 0 1 (simplicialFace k (-1) 1 β) =
      simplicialCyclesVertexRatio k 0 2 β := simplicialCyclesVertexRatio_simplicialFace 0 1 1 β
  have h2 : simplicialCyclesVertexRatio k 0 1 (simplicialFace k (-1) 2 β) =
      simplicialCyclesVertexRatio k 0 1 β := simplicialCyclesVertexRatio_simplicialFace 0 1 2 β
  rw [Fin.sum_univ_three, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, h0, h1, h2, ← h]
  simp

/-- On the `1`-simplex there is only one vertex ratio, up to sign. -/
private lemma simplicialCyclesVertexRatio_eq_zero_of_zero_one
    {α : simplicialCycles (Spec (.of k)) (-1) 1} (h : simplicialCyclesVertexRatio k 0 1 α = 0)
    (i j : Fin 2) : simplicialCyclesVertexRatio k i j α = 0 := by
  have h' := simplicialCyclesVertexRatio_add 1 0 1 α
  rw [h, add_zero, simplicialCyclesVertexRatio_self] at h'
  fin_cases i <;> fin_cases j
  exacts [simplicialCyclesVertexRatio_self _ _, h, h', simplicialCyclesVertexRatio_self _ _]

variable (k) in
/-- The vertex ratio, as a linear map on the term of degree one of the complex. -/
private def vertexRatioLinearMap :
    (simplicialCycleComplex k (Spec (.of k)) (-1)).X 1 →ₗ[ℤ] Additive kˣ :=
  (simplicialCyclesVertexRatio k (0 : Fin 2) 1).toIntLinearMap

/-- The boundaries in degree one are the cycles with trivial vertex ratio. -/
private lemma range_simplicialCycleComplex_d_two_one :
    LinearMap.range ((simplicialCycleComplex k (Spec (.of k)) (-1)).d 2 1).hom =
      LinearMap.ker (vertexRatioLinearMap k) := by
  refine le_antisymm ?_ fun α hα ↦ ?_
  · rintro _ ⟨β, rfl⟩
    exact (congrArg (vertexRatioLinearMap k) (simplicialCycleComplex_d_apply k β)).trans
      (simplicialCyclesVertexRatio_sum_simplicialFace β)
  · exact exists_simplicialCycleComplex_d_eq
      (fun i ↦ simplicialCycles_neg_one_zero_eq_zero _)
      (simplicialCyclesVertexRatio_eq_zero_of_zero_one hα)

variable (k) in
/-- The function `t_0 + c t_1` on the algebraic `1`-simplex over `k`, with values `1` and `c` at the
vertices. -/
def simplexUnitFunction (c : kˣ) : simplexVertexUnits k 1 :=
  ⟨simplexCoord _ 1 0 + simplexConst k 1 c * simplexCoord _ 1 1,
    mem_simplexVertexUnits_iff.mpr fun i ↦ by
      fin_cases i <;> simp [simplexVertexEval_simplexCoord]⟩

/-- The vertex ratio of the principal cycle of `t_0 + c t_1` is `c`. -/
lemma simplicialCyclesVertexRatio_simplexUnitFunction (c : kˣ) :
    simplicialCyclesVertexRatio k 0 1 (simplexDiv k 1 (.ofMul (simplexUnitFunction k c))) =
      .ofMul c := by
  rw [simplicialCyclesVertexRatio_simplexDiv]
  congr 1
  ext
  simp [simplexUnitFunction, simplexVertexEval_simplexCoord]

private lemma vertexRatioLinearMap_surjective : Function.Surjective (vertexRatioLinearMap k) :=
  fun c ↦ ⟨simplexDiv k 1 (.ofMul (simplexUnitFunction k c.toMul)),
    simplicialCyclesVertexRatio_simplexUnitFunction c.toMul⟩

variable (k) in
/-- **The first higher Chow group of a field in codimension one is the group of units.** The
homology in degree one of Bloch's cycle complex of `k` in codimension one is `kˣ`: the class of the
principal cycle of `f` corresponds to the quotient `f(1) / f(0)` of the values of `f` at the
vertices. -/
def simplicialCycleComplexHomologyOneEquiv :
    (simplicialCycleComplex k (Spec (.of k)) (-1)).homology 1 ≃ₗ[ℤ] Additive kˣ :=
  (HomologicalComplex.homologyLinearEquivQuotOfOutgoingDEqZero _ (i := 2) (by simp) (by simp)
      (k := 0) (by
        ext α; exact simplicialCycles_neg_one_zero_eq_zero (k := k) _)).trans <|
    (Submodule.quotEquivOfEq _ _ (range_simplicialCycleComplex_d_two_one (k := k))).trans <|
      LinearMap.quotKerEquivOfSurjective _ vertexRatioLinearMap_surjective

/-- The equivalence `Chow.simplicialCycleComplexHomologyOneEquiv` sends the class of a cycle to its
vertex ratio. -/
theorem simplicialCycleComplexHomologyOneEquiv_moduleCatKerHomologyClass
    {i : ℕ} (hi : (ComplexShape.down ℕ).next 1 = i)
    (z : LinearMap.ker ((simplicialCycleComplex k (Spec (.of k)) (-1)).d 1 i).hom) :
    simplicialCycleComplexHomologyOneEquiv k
      ((simplicialCycleComplex k (Spec (.of k)) (-1)).moduleCatKerHomologyClass hi z) =
        simplicialCyclesVertexRatio k 0 1 z.val := by
  obtain rfl : i = 0 := hi.symm.trans (by simp)
  rw [simplicialCycleComplexHomologyOneEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    HomologicalComplex.homologyLinearEquivQuotOfOutgoingDEqZero_moduleCatKerHomologyClass,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

/-- The class corresponding to a unit `c` is the class of the principal cycle of `t_0 + c t_1`. -/
theorem simplicialCycleComplexHomologyOneEquiv_symm_ofMul
    {i : ℕ} (hi : (ComplexShape.down ℕ).next 1 = i) (c : kˣ) :
    (simplicialCycleComplexHomologyOneEquiv k).symm (.ofMul c) =
      (simplicialCycleComplex k (Spec (.of k)) (-1)).moduleCatKerHomologyClass hi
        ⟨simplexDiv k 1 (.ofMul (simplexUnitFunction k c)), by
          obtain rfl : i = 0 := hi.symm.trans (by simp)
          exact simplicialCycles_neg_one_zero_eq_zero _⟩ := by
  rw [LinearEquiv.symm_apply_eq, simplicialCycleComplexHomologyOneEquiv_moduleCatKerHomologyClass]
  exact (simplicialCyclesVertexRatio_simplexUnitFunction c).symm

end TauCeti.AlgebraicGeometry.Chow
