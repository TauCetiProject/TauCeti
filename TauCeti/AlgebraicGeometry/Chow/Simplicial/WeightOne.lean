/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.AlgebraicGeometry.AffineSpace.Simplex.Functions
public import TauCeti.AlgebraicGeometry.Chow.PrincipalIntersection.PrincipalCycle
public import TauCeti.AlgebraicGeometry.Chow.Simplicial.HigherChowGroup
import TauCeti.AlgebraicGeometry.AffineSpace.Functions
import TauCeti.AlgebraicGeometry.Chow.DivisorClass
import TauCeti.AlgebraicGeometry.Scheme.SectionValue
import TauCeti.AlgebraicGeometry.Scheme.ZeroLocusComponents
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

* `Chow.simplexDiv`: the principal cycle of a function without zeros at the vertices, a
  face-admissible cycle;
* `Chow.exists_simplexDiv_sub_simplexDiv_eq`: every admissible cycle of codimension one is a
  difference of these;
* `Chow.simplicialCyclesVertexRatio`: the vertex ratios of a cycle;
* `Chow.mem_range_simplicialCycleComplex_d_two_one_iff`: the boundaries in degree one are the cycles
  with trivial vertex ratio;
* `Chow.simplicialCycleComplex_exactAt_add_two`: the complex is exact in degrees at least two;
* `Chow.simplicialCycleComplexHomologyOneEquiv`: the homology in degree one is `kˣ`, by the vertex
  ratio (`Chow.simplicialCycleComplexHomologyOneEquiv_moduleCatKerHomologyClass`). The unit `c` is
  the class of the principal cycle of `t_0 + c t_1`
  (`Chow.simplicialCycleComplexHomologyOneEquiv_symm_ofMul`);
* `Chow.higherChowGroupNegOneOneEquiv`, `Chow.isZero_higherChowGroup_neg_one_of_ne_one`: the same
  results for the higher Chow groups, `CH¹(k, 1) = kˣ` and `CH¹(k, n) = 0` for all integers `n ≠ 1`.

## References

* S. Bloch, *Algebraic cycles and higher K-theory*, Adv. Math. 61 (1986), 267–304, Theorem 6.1.
* C. Mazza, V. Voevodsky and C. Weibel, *Lecture notes on motivic cohomology*, Lecture 4 and
  Definition 17.1.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits Order
open AlgebraicGeometry.AffineSpace
open AlgebraicGeometry.Scheme.Modules (baseRingToGlobalSections baseRingToGlobalSections_apply)

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable {k : Type u} [Field k] {n : ℕ}

/-! ### Admissible cycles of codimension one -/

/-- The principal cycle of a function without zeros at the vertices is face-admissible, of
codimension one. -/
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
  · -- The restriction of `f` to a face has no zeros at the vertices of the face, so it is not zero.
    intro m φ y hy
    have hy' : y ∉ Scheme.basicOpen _ ((simplexMap _ φ).appTop f) := fun h ↦ by
      rw [← Scheme.preimage_basicOpen_top, Scheme.Hom.mem_preimage] at h
      exact support_principalCycle_subset f hx ((specializes_iff_mem_closure.mpr hy).mem_open
        (Scheme.basicOpen _ f).isOpen h)
    have h := Scheme.height_lt_height_genericPoint_of_notMem_basicOpen
      (ne_zero_of_mem_simplexVertexUnits (simplexMap_appTop_mem_simplexVertexUnits φ hf)) hy'
      (height_ne_top k y).lt_top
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
@[simp]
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
  let p : Spec (.of k) := IsLocalRing.closedPoint k
  have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  let φ : Fin (0 + 1) ↪o Fin (n + 1) := .ofStrictMono (fun _ ↦ i) (Subsingleton.strictMono _)
  have hφ : simplexMap _ φ (simplexVertex _ 0 p) = simplexVertex _ i p := by
    rw [← Scheme.Hom.comp_apply, simplexVertex_comp_simplexMap, OrderEmbedding.coe_ofStrictMono]
  have hp : simplexVertex _ i p ∉ Scheme.basicOpen _ f := by
    rw [Scheme.Hom.apply_closedPoint_mem_basicOpen_iff, Scheme.Hom.sectionValue_top,
      ← simplexVertexEval_apply, h]
    simp
  obtain ⟨b, -, hb⟩ := isAdmissibleSimplexSupport_iff.mp hx φ (simplexVertex _ 0 p)
    (specializes_iff_mem_closure.mp ((hf _).mp (hφ ▸ hp)))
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
    refine zsmul_mem (AddMonoidHom.mem_range.mpr ⟨.of (.ofMul ⟨f,
      mem_simplexVertexUnits_iff_ne_zero.mpr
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
      ∃ c : k, c ≠ 0 ∧ baseRingToGlobalSections k _ c * g.val = f.val := by
  rw [Subtype.ext_iff, coe_simplexDiv, coe_simplexDiv, toMul_ofMul, toMul_ofMul,
    eq_comm, principalCycle_eq_iff_associated
    (ne_zero_of_mem_simplexVertexUnits g.property) (ne_zero_of_mem_simplexVertexUnits f.property)]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨c, hc, hca⟩ := isUnit_appTop_iff.mp a.isUnit
    exact ⟨c, hc.ne_zero, by rw [baseRingToGlobalSections_apply, hca, mul_comm, ha]⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨((isUnit_iff_ne_zero.mpr hc).map (baseRingToGlobalSections k _)).unit, by
      rw [IsUnit.unit_spec, mul_comm]; exact h⟩

/-! ### Vertex ratios -/

private lemma ker_simplexDivLift_le (i j : Fin (n + 1)) :
    (simplexDivLift (k := k) (n := n)).ker ≤
      (Algebra.GrothendieckAddGroup.lift (simplexVertexRatio k i j).toAdditive).ker := by
  -- Functions with the same principal cycle have the same vertex ratio.
  have key (f g : Additive (simplexVertexUnits k n)) (hfg : simplexDiv k n f = simplexDiv k n g) :
      (simplexVertexRatio k i j).toAdditive f = (simplexVertexRatio k i j).toAdditive g := by
    obtain ⟨f, rfl⟩ := Additive.ofMul.surjective f
    obtain ⟨g, rfl⟩ := Additive.ofMul.surjective g
    obtain ⟨c, hc, h⟩ := simplexDiv_ofMul_eq_iff.mp hfg
    apply Additive.toMul.injective
    ext
    simp only [MonoidHom.toAdditive_apply_apply, toMul_ofMul, simplexVertexRatio_apply,
      Units.val_div_eq_div_val, coe_simplexVertexValue, ← h, map_mul,
      simplexVertexEval_baseRingToGlobalSections]
    exact mul_div_mul_left _ _ hc
  -- Both lifts at `x` are the differences of the values at the same two functions.
  intro x hx
  rw [AddMonoidHom.mem_ker, simplexDivLift, Algebra.GrothendieckAddGroup.lift_apply,
    sub_eq_zero] at hx
  rw [AddMonoidHom.mem_ker, Algebra.GrothendieckAddGroup.lift_apply, sub_eq_zero]
  exact key _ _ hx

variable (k) in
/-- The **vertex ratio** of a face-admissible cycle of codimension one on the algebraic simplex over
`k`: the homomorphism with value `f(j) / f(i)` on the principal cycle of `f`
(`Chow.simplicialCyclesVertexRatio_simplexDiv`). -/
def simplicialCyclesVertexRatio (i j : Fin (n + 1)) :
    simplicialCycles (Spec (.of k)) (-1) n →+ Additive kˣ :=
  (simplexDivLift (k := k) (n := n)).liftOfSurjective simplexDivLift_surjective
    ⟨Algebra.GrothendieckAddGroup.lift (simplexVertexRatio k i j).toAdditive,
      ker_simplexDivLift_le i j⟩

/-- The vertex ratio of the principal cycle of `f` is `f(j) / f(i)`. -/
@[simp]
theorem simplicialCyclesVertexRatio_simplexDiv (i j : Fin (n + 1)) (f : simplexVertexUnits k n) :
    simplicialCyclesVertexRatio k i j (simplexDiv k n (.ofMul f)) =
      .ofMul (simplexVertexValue k j f / simplexVertexValue k i f) := by
  rw [← Algebra.GrothendieckAddGroup.lift_of (simplexDiv k n), ← simplexDivLift,
    simplicialCyclesVertexRatio, AddMonoidHom.liftOfRightInverse_comp_apply,
    Algebra.GrothendieckAddGroup.lift_of, MonoidHom.toAdditive_apply_apply, toMul_ofMul,
    simplexVertexRatio_apply]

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
@[simp]
theorem simplicialCyclesVertexRatio_simplicialFace (i j : Fin (n + 1)) (l : Fin (n + 2))
    (α : simplicialCycles (Spec (.of k)) (-1) (n + 1)) :
    simplicialCyclesVertexRatio k i j (simplicialFace k (-1) l α) =
      simplicialCyclesVertexRatio k (l.succAbove i) (l.succAbove j) α := by
  obtain ⟨f, g, rfl⟩ := exists_simplexDiv_sub_simplexDiv_eq α
  obtain ⟨f, rfl⟩ := Additive.ofMul.surjective f
  obtain ⟨g, rfl⟩ := Additive.ofMul.surjective g
  simp only [map_sub, simplicialFace_simplexDiv, simplicialCyclesVertexRatio_simplexDiv,
    simplexVertexValue_simplexMap_appTop]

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
  let G := (cubeForget (Spec (.of k)) (0 : Fin (n + 2))).appTop g.val
  have hG : G ∈ simplexVertexUnits k (n + 2) := by
    simpa only [simplexMap_predAbove] using
      simplexMap_appTop_mem_simplexVertexUnits (Fin.predAbove (0 : Fin (n + 2))) g.property
  have hG0 : (simplexMap _ (0 : Fin (n + 3)).succAbove).appTop G = g.val :=
    simplexMap_succAbove_appTop_cubeForget_appTop 0 (.inl Fin.castSucc_zero.symm) _
  have hGF : G + F ∈ simplexVertexUnits k (n + 2) := by
    refine mem_simplexVertexUnits_iff.mpr fun j ↦ ?_
    -- Every vertex lies on a face other than the first one, and there `F` vanishes.
    obtain ⟨i, hij, hi0⟩ := Fin.exists_ne_and_ne_of_two_lt j 0 (by omega)
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi0
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hij.symm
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
  have hf := mem_simplexVertexUnits_iff_ne_zero.mp f.property
  have hg := mem_simplexVertexUnits_iff_ne_zero.mp g.property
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
  let g' : simplexVertexUnits k (n + 1) := ⟨baseRingToGlobalSections k _ c * g.val,
    mem_simplexVertexUnits_iff_ne_zero.mpr fun i ↦ by
      rw [map_mul, simplexVertexEval_baseRingToGlobalSections]
      exact mul_ne_zero hc (hg i)⟩
  rw [← simplexDiv_ofMul_eq_iff (f := g').mpr ⟨c, hc, rfl⟩]
  refine exists_simplicialFace_eq_simplexDiv_sub fun i ↦ ?_
  have := h i
  rw [map_sub, sub_eq_zero, simplicialFace_simplexDiv, simplicialFace_simplexDiv] at this
  obtain ⟨d, -, hd⟩ := simplexDiv_ofMul_eq_iff.mp this
  obtain rfl : d = c := by
    have := congr(simplexVertexEval k 0 $hd)
    simp only [map_mul, simplexVertexEval_baseRingToGlobalSections,
      simplexVertexEval_simplexMap_appTop, hcv] at this
    exact mul_right_cancel₀ (hg _) this
  exact hd.symm.trans (by rw [map_mul, Scheme.Hom.appTop_baseRingToGlobalSections])

/-! ### The complex

The groups in `simplicialCycleComplex k (Spec (.of k)) (-1)` are
`simplicialCycles (Spec (.of k)) (-1) n` only by definition (`simplicialCycleModule_obj`), so an
admissible cycle can be used directly as an element of the complex. But `rw` does not identify the
two forms of the group, so the proofs below combine equations about faces and differentials by
`.trans` and `exact`. -/

/-- An admissible cycle of codimension one with zero faces and trivial vertex ratios is a
boundary. -/
theorem exists_simplicialCycleComplex_d_eq {α : simplicialCycles (Spec (.of k)) (-1) (n + 1)}
    (h : ∀ i, simplicialFace k (-1) i α = 0)
    (h' : ∀ i j, simplicialCyclesVertexRatio k i j α = 0) :
    ∃ β, (simplicialCycleComplex k (Spec (.of k)) (-1)).d (n + 2) (n + 1) β = α := by
  obtain ⟨β, h0, hs⟩ := exists_simplicialFace_eq_of_simplicialFace_eq_zero h h'
  exact ⟨β, (SimplicialObject.alternatingFaceMapComplex_d_apply_of_δ_succ_eq_zero _
    fun i ↦ (simplicialCycleModule_δ_apply k i.succ β).trans (hs i)).trans
      ((simplicialCycleModule_δ_apply k 0 β).trans h0)⟩

/-- In dimension at least two, a cycle with zero faces has trivial vertex ratios, since any two
vertices lie on a common face. -/
private lemma simplicialCyclesVertexRatio_eq_zero_of_simplicialFace_eq_zero
    {α : simplicialCycles (Spec (.of k)) (-1) (n + 2)} (h : ∀ i, simplicialFace k (-1) i α = 0)
    (i j : Fin (n + 3)) : simplicialCyclesVertexRatio k i j α = 0 := by
  obtain ⟨l, hli, hlj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by omega)
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hli.symm
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hlj.symm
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
  Subtype.ext <| AddSubgroup.mem_bot.mp <|
    (simplicialCycles_eq_bot_of_neg (by simp)).le α.property

/-- The vertex ratio of a boundary is trivial, by the cocycle identity. -/
private lemma simplicialCyclesVertexRatio_sum_simplicialFace
    (β : simplicialCycles (Spec (.of k)) (-1) 2) :
    simplicialCyclesVertexRatio k 0 1
      (∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) • simplicialFace k (-1) i β) = 0 := by
  have h := simplicialCyclesVertexRatio_add 0 1 2 β
  -- The vertices of the three faces of the `2`-simplex.
  have h00 : (0 : Fin 3).succAbove (0 : Fin 2) = 1 := by decide
  have h01 : (0 : Fin 3).succAbove (1 : Fin 2) = 2 := by decide
  have h10 : (1 : Fin 3).succAbove (0 : Fin 2) = 0 := by decide
  have h11 : (1 : Fin 3).succAbove (1 : Fin 2) = 2 := by decide
  have h20 : (2 : Fin 3).succAbove (0 : Fin 2) = 0 := by decide
  have h21 : (2 : Fin 3).succAbove (1 : Fin 2) = 1 := by decide
  simp only [Fin.sum_univ_three, map_add, map_zsmul, simplicialCyclesVertexRatio_simplicialFace,
    h00, h01, h10, h11, h20, h21, ← h]
  simp

/-- On the `1`-simplex there is only one vertex ratio, up to sign. -/
private lemma simplicialCyclesVertexRatio_eq_zero_of_zero_one
    {α : simplicialCycles (Spec (.of k)) (-1) 1} (h : simplicialCyclesVertexRatio k 0 1 α = 0)
    (i j : Fin 2) : simplicialCyclesVertexRatio k i j α = 0 := by
  have h' := simplicialCyclesVertexRatio_add 1 0 1 α
  rw [h, add_zero, simplicialCyclesVertexRatio_self] at h'
  fin_cases i <;> fin_cases j
  exacts [simplicialCyclesVertexRatio_self _ _, h, h', simplicialCyclesVertexRatio_self _ _]

/-- **Boundaries in degree one.** A cycle on the `1`-simplex is a boundary exactly when its vertex
ratio is trivial. -/
theorem mem_range_simplicialCycleComplex_d_two_one_iff
    {α : simplicialCycles (Spec (.of k)) (-1) 1} :
    α ∈ LinearMap.range ((simplicialCycleComplex k (Spec (.of k)) (-1)).d 2 1).hom ↔
      simplicialCyclesVertexRatio k 0 1 α = 0 := by
  refine ⟨?_, fun hα ↦ ?_⟩
  · rintro ⟨β, rfl⟩
    exact (congrArg (simplicialCyclesVertexRatio k 0 1) (simplicialCycleComplex_d_apply k β)).trans
      (simplicialCyclesVertexRatio_sum_simplicialFace β)
  · refine (LinearMap.mem_range
      (f := ((simplicialCycleComplex k (Spec (.of k)) (-1)).d 2 1).hom)).mpr ?_
    exact exists_simplicialCycleComplex_d_eq
      (fun i ↦ simplicialCycles_neg_one_zero_eq_zero _)
      (simplicialCyclesVertexRatio_eq_zero_of_zero_one hα)

/-- The vertex ratio of the principal cycle of `t_0 + c t_1` is `c`. -/
lemma simplicialCyclesVertexRatio_simplexUnitFunction (c : kˣ) :
    simplicialCyclesVertexRatio k 0 1 (simplexDiv k 1 (.ofMul (simplexUnitFunction k c))) =
      .ofMul c := by
  simp

variable (k) in
/-- **The first higher Chow group of a field in codimension one is the group of units.** The
homology in degree one of Bloch's cycle complex of `k` in codimension one is `kˣ`: the class of the
principal cycle of `f` corresponds to the quotient `f(1) / f(0)` of the values of `f` at the
vertices. -/
def simplicialCycleComplexHomologyOneEquiv :
    (simplicialCycleComplex k (Spec (.of k)) (-1)).homology 1 ≃ₗ[ℤ] Additive kˣ :=
  HomologicalComplex.homologyLinearEquivOfSurjective _ (m := 0) (by simp) (p := 2) (by simp)
    ((simplicialCyclesVertexRatio k (0 : Fin 2) 1).toIntLinearMap.domRestrict _)
    (fun c ↦ ⟨⟨simplexDiv k 1 (.ofMul (simplexUnitFunction k c.toMul)),
      LinearMap.mem_ker.mpr (simplicialCycles_neg_one_zero_eq_zero _)⟩,
        simplicialCyclesVertexRatio_simplexUnitFunction c.toMul⟩)
    fun _ ↦ mem_range_simplicialCycleComplex_d_two_one_iff.symm

/-- The equivalence `Chow.simplicialCycleComplexHomologyOneEquiv` sends the class of a cycle to its
vertex ratio. -/
theorem simplicialCycleComplexHomologyOneEquiv_moduleCatKerHomologyClass
    {i : ℕ} (hi : (ComplexShape.down ℕ).next 1 = i)
    (z : LinearMap.ker ((simplicialCycleComplex k (Spec (.of k)) (-1)).d 1 i).hom) :
    simplicialCycleComplexHomologyOneEquiv k
      ((simplicialCycleComplex k (Spec (.of k)) (-1)).moduleCatKerHomologyClass hi z) =
        simplicialCyclesVertexRatio k 0 1 z.val := by
  obtain rfl : i = 0 := hi.symm.trans (by simp)
  rw [simplicialCycleComplexHomologyOneEquiv]
  exact (HomologicalComplex.homologyLinearEquivOfSurjective_moduleCatKerHomologyClass ..).trans <|
    (LinearMap.domRestrict_apply ..).trans <|
      congrFun (AddMonoidHom.coe_toIntLinearMap (simplicialCyclesVertexRatio k (0 : Fin 2) 1)) _

/-- The class corresponding to a unit `c` is the class of the principal cycle of `t_0 + c t_1`. -/
theorem simplicialCycleComplexHomologyOneEquiv_symm_ofMul
    {i : ℕ} (hi : (ComplexShape.down ℕ).next 1 = i) (c : kˣ) :
    (simplicialCycleComplexHomologyOneEquiv k).symm (.ofMul c) =
      (simplicialCycleComplex k (Spec (.of k)) (-1)).moduleCatKerHomologyClass hi
        ⟨simplexDiv k 1 (.ofMul (simplexUnitFunction k c)), by
          obtain rfl : i = 0 := hi.symm.trans (by simp)
          exact LinearMap.mem_ker.mpr (simplicialCycles_neg_one_zero_eq_zero _)⟩ := by
  rw [LinearEquiv.symm_apply_eq, simplicialCycleComplexHomologyOneEquiv_moduleCatKerHomologyClass]
  exact (simplicialCyclesVertexRatio_simplexUnitFunction c).symm

/-! ### The higher Chow groups -/

variable (k) in
/-- **`CH¹(k, 1) = kˣ`.** The higher Chow group of a field `k` in codimension one, that is, in
dimension grading `-1`, and in degree one is the group of units: the class of the principal cycle of
`f` corresponds to the quotient `f(1) / f(0)` of the values of `f` at the vertices. -/
def higherChowGroupNegOneOneEquiv :
    higherChowGroup k (Spec (.of k)) (-1) 1 ≃ₗ[ℤ] Additive kˣ :=
  (higherChowGroupIso k (Spec (.of k)) (-1) Nat.cast_one).toLinearEquiv ≪≫ₗ
    simplicialCycleComplexHomologyOneEquiv k

/-- The equivalence `Chow.higherChowGroupNegOneOneEquiv` sends the class of a cycle to its vertex
ratio. -/
theorem higherChowGroupNegOneOneEquiv_moduleCatKerHomologyClass
    {i : ℕ} (hi : (ComplexShape.down ℕ).next 1 = i)
    (z : LinearMap.ker ((simplicialCycleComplex k (Spec (.of k)) (-1)).d 1 i).hom) :
    higherChowGroupNegOneOneEquiv k ((higherChowGroupIso k (Spec (.of k)) (-1) Nat.cast_one).inv
      ((simplicialCycleComplex k (Spec (.of k)) (-1)).moduleCatKerHomologyClass hi z)) =
        simplicialCyclesVertexRatio k 0 1 z.val := by
  rw [higherChowGroupNegOneOneEquiv, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply,
    Iso.inv_hom_id_apply, simplicialCycleComplexHomologyOneEquiv_moduleCatKerHomologyClass]

/-- The class in `CH¹(k, 1)` corresponding to a unit `c` is the class of the principal cycle of
`t_0 + c t_1`. -/
theorem higherChowGroupNegOneOneEquiv_symm_ofMul
    {i : ℕ} (hi : (ComplexShape.down ℕ).next 1 = i) (c : kˣ) :
    (higherChowGroupNegOneOneEquiv k).symm (.ofMul c) =
      (higherChowGroupIso k (Spec (.of k)) (-1) Nat.cast_one).inv
        ((simplicialCycleComplex k (Spec (.of k)) (-1)).moduleCatKerHomologyClass hi
          ⟨simplexDiv k 1 (.ofMul (simplexUnitFunction k c)), by
            obtain rfl : i = 0 := hi.symm.trans (by simp)
            exact LinearMap.mem_ker.mpr (simplicialCycles_neg_one_zero_eq_zero _)⟩) := by
  rw [LinearEquiv.symm_apply_eq, higherChowGroupNegOneOneEquiv_moduleCatKerHomologyClass]
  exact (simplicialCyclesVertexRatio_simplexUnitFunction c).symm

variable (k) in
/-- **`CH¹(k, n) = 0` for `n ≠ 1`.** The higher Chow groups of a field in codimension one vanish in
all degrees other than one. -/
theorem isZero_higherChowGroup_neg_one_of_ne_one {n : ℤ} (hn : n ≠ 1) :
    IsZero (higherChowGroup k (Spec (.of k)) (-1) n) := by
  obtain hn | hn := hn.lt_or_gt
  · exact isZero_higherChowGroup_of_add_neg k (by omega)
  · obtain ⟨m, rfl⟩ := Int.le.dest (show 2 ≤ n by omega)
    exact (simplicialCycleComplex_exactAt_add_two k m).isZero_homology.of_iso
      (higherChowGroupIso k _ (-1) (by push_cast; ring))

end TauCeti.AlgebraicGeometry.Chow
