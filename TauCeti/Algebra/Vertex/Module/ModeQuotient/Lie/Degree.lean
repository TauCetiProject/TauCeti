/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Module.ModeQuotient.Lie.Basic
public import TauCeti.Algebra.Vertex.FieldDegree

/-!
# Degrees on the mode Lie algebra

Let `G : ℤ → Submodule R V` be any integer-indexed family of state pieces. The generator
`a(m)` of the derivative quotient `ModeQuotient A` with `a ∈ G p` has degree `p - m - 1`, and
`TauCeti.FormalVertexAxioms.ModeQuotient.degreeSubmodule A G d` is the span of the generators of
degree `d`. The translation relation `(T a)(m) = -m a(m - 1)` is homogeneous for this degree,
which is why the pieces are taken in the quotient.

When every field of a state of `G p` has weight `p` (`VertexOperator.HasWeight`), the bracket
adds degrees, so the degree-zero piece is a Lie subalgebra, and a weak module whose fields have
the same weights is acted on by the degree-`d` piece through maps of degree `d`. When the state
pieces form an internal direct sum and translation raises their degree by one, so do the degree
pieces: the degree-`d` projection `a(m) ↦ (π_{d+m+1} a)(m)` descends to the quotient because it
commutes with the translation relation. No finiteness or conformal hypothesis is needed.

## Main definitions

* `TauCeti.FormalVertexAxioms.ModeQuotient.degreeSubmodule`: the degree-`d` piece of the mode
  quotient.
* `TauCeti.FormalVertexAxioms.ModeQuotient.degreeZeroLieSubalgebra`: the degree-zero piece as a
  Lie subalgebra of the mode Lie algebra.

## Main results

* `TauCeti.FormalVertexAxioms.ModeQuotient.degreeSubmodule_le_iff` and
  `TauCeti.FormalVertexAxioms.ModeQuotient.generator_mem_degreeSubmodule`: elimination and
  introduction for the degree pieces.
* `TauCeti.FormalVertexAxioms.ModeQuotient.iSup_degreeSubmodule`: if the state pieces span `V`, the
  degree pieces span the mode quotient.
* `TauCeti.FormalVertexAxioms.ModeQuotient.bracket_mem_degreeSubmodule`: the bracket of elements of
  degrees `d` and `e` has degree `d + e`.
* `TauCeti.FormalVertexAxioms.ModeQuotient.isHomogeneous_action`: on a weak module with
  compatible weights, an element of degree `d` acts by a map of degree `d`.
* `TauCeti.FormalVertexAxioms.ModeQuotient.isInternal_degreeSubmodule`: the degree pieces form an
  internal direct sum.

## References

* C. Dong, H. Li, G. Mason, *Vertex operator algebras and associative algebras*, J. Algebra 206
  (1998), arXiv:q-alg/9612010v1, §3, the degree `wt v - m - 1` on the quotient (3.1) and its
  bracket (3.2).
-/

public section
noncomputable section

namespace TauCeti.FormalVertexAxioms.ModeQuotient

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

section Degree

variable (A : FormalVertexAxioms R V) (G : ℤ → Submodule R V)

/-- The degree-`d` piece of the mode quotient, spanned by the generators `a(m)` with
`a ∈ G (d + m + 1)`, that is, of degree `wt a - m - 1 = d`. -/
def degreeSubmodule (d : ℤ) : Submodule R (ModeQuotient A) :=
  ⨆ m : ℤ, (G (d + m + 1)).map (generatorₗ A m)

variable {A G}

/-- A submodule contains the degree-`d` piece exactly when it contains every generator `a(m)`
with `a ∈ G (d + m + 1)`. -/
theorem degreeSubmodule_le_iff {P : Submodule R (ModeQuotient A)} {d : ℤ} :
    degreeSubmodule A G d ≤ P ↔ ∀ (a : V) (m : ℤ), a ∈ G (d + m + 1) → generator A a m ∈ P := by
  simp only [degreeSubmodule, iSup_le_iff, Submodule.map_le_iff_le_comap]
  exact ⟨fun h a m ha ↦ by simpa only [Submodule.mem_comap, generatorₗ_apply] using h m ha,
    fun h m a ha ↦ by simpa only [Submodule.mem_comap, generatorₗ_apply] using h a m ha⟩

/-- The generator `a(m)` with `a ∈ G p` lies in the piece of degree `p - m - 1`. -/
theorem generator_mem_degreeSubmodule {a : V} {p m d : ℤ} (ha : a ∈ G p) (hd : p - m - 1 = d) :
    generator A a m ∈ degreeSubmodule A G d := by
  have hp : d + m + 1 = p := by omega
  exact (degreeSubmodule_le_iff (P := degreeSubmodule A G d)).1 le_rfl a m (by rwa [hp])

/-- If the state pieces span `V`, the degree pieces span the mode quotient. -/
theorem iSup_degreeSubmodule (hG : ⨆ p, G p = ⊤) : ⨆ d, degreeSubmodule A G d = ⊤ := by
  rw [eq_top_iff, ← span_range_generator A, Submodule.span_le, Set.range_subset_iff]
  rintro ⟨a, m⟩
  rw [SetLike.mem_coe]
  have ha : a ∈ ⨆ p, G p := by
    rw [hG]
    exact Submodule.mem_top
  exact Submodule.iSup_induction G
    (motive := fun a ↦ generator A a m ∈ ⨆ d, degreeSubmodule A G d) ha
    (fun p a ha ↦ Submodule.mem_iSup_of_mem (p - m - 1) (generator_mem_degreeSubmodule ha rfl))
    (by simp)
    (fun a b ha hb ↦ by
      rw [generator_add]
      exact Submodule.add_mem _ ha hb)

/-- Under the field-weight hypothesis, the bracket of two generators of degrees `p - m - 1`
and `q - k - 1` has their total degree. -/
theorem bracket_generator_mem_degreeSubmodule
    (hG : ∀ {p : ℤ} {a : V}, a ∈ G p → VertexOperator.HasWeight G p (A.field a))
    {a b : V} {p q m k r : ℤ} (ha : a ∈ G p) (hb : b ∈ G q)
    (hr : p - m - 1 + (q - k - 1) = r) :
    bracket A (generator A a m) (generator A b k) ∈ degreeSubmodule A G r := by
  obtain ⟨N, hN⟩ := (A.field a).exists_forall_ncoeff_apply_eq_zero b
  rw [bracket_generator_eq_sum A a b m k (N := N) fun i hi ↦ hN i (by exact_mod_cast hi)]
  apply Submodule.sum_mem
  intro i _
  -- `a₍ᵢ₎ b` has weight `q + p - i - 1`, so its `(m + k - i)`-th generator has degree `r`
  exact zsmul_mem (generator_mem_degreeSubmodule ((hG ha).map_mem i hb) (by omega)) _

/-- **The bracket adds degrees.** If every field of a state of `G p` has weight `p`, the bracket
of elements of degrees `d` and `e` has degree `d + e`. -/
theorem bracket_mem_degreeSubmodule
    (hG : ∀ {p : ℤ} {a : V}, a ∈ G p → VertexOperator.HasWeight G p (A.field a))
    {x y : ModeQuotient A} {d e : ℤ} (hx : x ∈ degreeSubmodule A G d)
    (hy : y ∈ degreeSubmodule A G e) :
    bracket A x y ∈ degreeSubmodule A G (d + e) := by
  -- first for a generator on the left and any `y`, then for any `x`
  have hgen (a : V) (m : ℤ) (ha : a ∈ G (d + m + 1)) :
      degreeSubmodule A G e ≤ (degreeSubmodule A G (d + e)).comap (bracket A (generator A a m)) :=
    degreeSubmodule_le_iff.2 fun b k hb ↦
      Submodule.mem_comap.2 (bracket_generator_mem_degreeSubmodule hG ha hb (by ring))
  have hle : degreeSubmodule A G d ≤ (degreeSubmodule A G (d + e)).comap ((bracket A).flip y) :=
    degreeSubmodule_le_iff.2 fun a m ha ↦ Submodule.mem_comap.2 (by
      rw [LinearMap.flip_apply]
      exact Submodule.mem_comap.1 (hgen a m ha hy))
  simpa only [LinearMap.flip_apply] using Submodule.mem_comap.1 (hle hx)

/-- **Degree of the weak-module action.** If every field of a state of `G p` acts on the weak
module with weight `p` for the pieces `H`, an element of degree `d` acts by a map of degree
`d`. -/
theorem isHomogeneous_action {M : Type*} [AddCommGroup M] [Module R M] (B : A.WeakModule M)
    {H : ℤ → Submodule R M}
    (hB : ∀ {p : ℤ} {a : V}, a ∈ G p → VertexOperator.HasWeight H p (B.field a))
    {x : ModeQuotient A} {d : ℤ} (hx : x ∈ degreeSubmodule A G d) :
    (action A B x).IsHomogeneous H H d := by
  have hle : degreeSubmodule A G d ≤
      (LinearMap.homogeneousSubmodule (S := R) H H d).comap (action A B) :=
    degreeSubmodule_le_iff.2 fun a m ha ↦ by
      rw [Submodule.mem_comap, action_generator, LinearMap.mem_homogeneousSubmodule]
      simpa only [show d + m + 1 - m - 1 = d by ring] using (hB ha).isHomogeneous m
  exact LinearMap.mem_homogeneousSubmodule.1 (Submodule.mem_comap.1 (hle hx))

end Degree

section Internal

variable {A : FormalVertexAxioms R V} {G : ℤ → Submodule R V} (hGi : DirectSum.IsInternal G)
  (hT : ∀ {p : ℤ} {a : V}, a ∈ G p → A.translation a ∈ G (p + 1))

/-- The projection of `V` onto `G p` along the other pieces. -/
private noncomputable def stateProj (p : ℤ) : V →ₗ[R] V :=
  letI := hGi.chooseDecomposition
  (G p).subtype ∘ₗ DirectSum.component R ℤ (fun i ↦ G i) p ∘ₗ
    (DirectSum.decomposeLinearEquiv G).toLinearMap

private theorem stateProj_apply (p : ℤ) (a : V) :
    letI := hGi.chooseDecomposition
    stateProj hGi p a = (DirectSum.decompose G a p : V) := by
  let := hGi.chooseDecomposition
  simp only [stateProj, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    DirectSum.decomposeLinearEquiv_apply, ← DirectSum.apply_eq_component,
    Submodule.subtype_apply]

private theorem stateProj_of_mem_self {p : ℤ} {a : V} (ha : a ∈ G p) :
    stateProj hGi p a = a := by
  let := hGi.chooseDecomposition
  rw [stateProj_apply]
  exact DirectSum.decompose_of_mem_same G ha

private theorem stateProj_of_mem_ne {p q : ℤ} {a : V} (ha : a ∈ G q) (hqp : q ≠ p) :
    stateProj hGi p a = 0 := by
  let := hGi.chooseDecomposition
  rw [stateProj_apply]
  exact DirectSum.decompose_of_mem_ne G ha hqp

include hT in
/-- Projection commutes with translation up to the degree shift. -/
private theorem stateProj_translation (p : ℤ) (a : V) :
    stateProj hGi (p + 1) (A.translation a) = A.translation (stateProj hGi p a) := by
  have ha : a ∈ ⨆ q, G q := by
    rw [hGi.submodule_iSup_eq_top]
    exact Submodule.mem_top
  refine Submodule.iSup_induction G
    (motive := fun a ↦ stateProj hGi (p + 1) (A.translation a) =
      A.translation (stateProj hGi p a)) ha (fun q a ha ↦ ?_) (by simp)
    (fun a b ha hb ↦ by simp only [map_add, ha, hb])
  by_cases h : q = p
  · subst h
    rw [stateProj_of_mem_self hGi (hT ha), stateProj_of_mem_self hGi ha]
  · rw [stateProj_of_mem_ne hGi (hT ha) (by omega), stateProj_of_mem_ne hGi ha h, map_zero]

include hT in
/-- The degree-`d` projection of the mode quotient: `a(m) ↦ (π_{d+m+1} a)(m)`. -/
private noncomputable def degreeProj (d : ℤ) : ModeQuotient A →ₗ[R] ModeQuotient A :=
  lift A (fun m ↦ generatorₗ A m ∘ₗ stateProj hGi (d + m + 1)) (by
    intro a m
    simp only [LinearMap.comp_apply, generatorₗ_apply]
    rw [stateProj_translation hGi hT (d + m) a, generator_translation,
      show d + (m - 1) + 1 = d + m by ring, neg_smul, neg_add_cancel])

include hT in
private theorem degreeProj_generator (d m : ℤ) (a : V) :
    degreeProj hGi hT d (generator A a m) = generator A (stateProj hGi (d + m + 1) a) m := by
  simp [degreeProj]

include hT in
private theorem degreeProj_of_mem_self {d : ℤ} {x : ModeQuotient A}
    (hx : x ∈ degreeSubmodule A G d) : degreeProj hGi hT d x = x := by
  have hle : degreeSubmodule A G d ≤ LinearMap.ker (degreeProj hGi hT d - LinearMap.id) :=
    degreeSubmodule_le_iff.2 fun a m ha ↦ by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, degreeProj_generator,
        stateProj_of_mem_self hGi ha, LinearMap.id_apply, sub_self]
  simpa [sub_eq_zero] using hle hx

include hT in
private theorem degreeProj_of_mem_ne {d e : ℤ} {x : ModeQuotient A}
    (hx : x ∈ degreeSubmodule A G e) (hed : e ≠ d) : degreeProj hGi hT d x = 0 := by
  have hle : degreeSubmodule A G e ≤ LinearMap.ker (degreeProj hGi hT d) :=
    degreeSubmodule_le_iff.2 fun a m ha ↦ by
      rw [LinearMap.mem_ker, degreeProj_generator, stateProj_of_mem_ne hGi ha (by omega),
        generator_zero]
  exact hle hx

include hGi hT in
/-- **The degree pieces are independent**, when the state pieces form an internal direct sum
and translation raises their degree by one. -/
theorem iSupIndep_degreeSubmodule : iSupIndep (degreeSubmodule A G) := by
  intro d
  rw [Submodule.disjoint_def]
  intro x hx hx'
  -- the degree-`d` projection fixes `x` and kills every other degree piece
  have hker : (⨆ e, ⨆ (_ : e ≠ d), degreeSubmodule A G e) ≤
      LinearMap.ker (degreeProj hGi hT d) :=
    iSup₂_le fun e he y hy ↦ LinearMap.mem_ker.2 (degreeProj_of_mem_ne hGi hT hy he)
  rw [← degreeProj_of_mem_self hGi hT hx]
  exact hker hx'

include hGi hT in
/-- **The degree grading of the mode quotient** is an internal direct sum, when the state
pieces form an internal direct sum and translation raises their degree by one. -/
theorem isInternal_degreeSubmodule : DirectSum.IsInternal (degreeSubmodule A G) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_degreeSubmodule hGi hT) (iSup_degreeSubmodule hGi.submodule_iSup_eq_top)

end Internal

section Lie

variable [Algebra ℚ R] (A : FormalVertexAxioms R V) (G : ℤ → Submodule R V)

/-- The degree-zero piece of the mode quotient, as a Lie subalgebra of the mode Lie algebra,
when every field of a state of `G p` has weight `p`. -/
def degreeZeroLieSubalgebra
    (hG : ∀ {p : ℤ} {a : V}, a ∈ G p → VertexOperator.HasWeight G p (A.field a)) :
    letI := lieRing A
    letI := lieAlgebra A
    LieSubalgebra R (ModeQuotient A) :=
  letI := lieRing A
  letI := lieAlgebra A
  { toSubmodule := degreeSubmodule A G 0
    lie_mem' := fun {x y} hx hy ↦ by
      have h : bracket A x y ∈ degreeSubmodule A G 0 := by
        simpa only [add_zero] using bracket_mem_degreeSubmodule hG hx hy
      exact h }

/-- Membership in the degree-zero Lie subalgebra is membership in the degree-zero piece. -/
@[simp]
theorem mem_degreeZeroLieSubalgebra
    (hG : ∀ {p : ℤ} {a : V}, a ∈ G p → VertexOperator.HasWeight G p (A.field a))
    (x : ModeQuotient A) :
    letI := lieRing A
    letI := lieAlgebra A
    x ∈ degreeZeroLieSubalgebra A G hG ↔ x ∈ degreeSubmodule A G 0 :=
  Iff.rfl

end Lie

end TauCeti.FormalVertexAxioms.ModeQuotient
