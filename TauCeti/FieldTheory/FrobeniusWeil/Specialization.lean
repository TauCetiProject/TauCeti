/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Normal.Defs
public import TauCeti.FieldTheory.Finite.Frobenius
public import TauCeti.FieldTheory.FrobeniusWeil.Basic
public import TauCeti.FieldTheory.WeilGroup
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.FieldTheory.IsAlgClosed.Factor

/-!
# From the Frobenius–Weil group to the product of the Weil groups

Let `(F i)` be a finite family of function fields of curves over a finite field `k`, let `κ` be an
algebraic closure of `k`, and let `Q` be the fraction field of `(⨂[k] i, F i) ⊗[k] κ`, the function
field over `κ` of the product of the curves. Let `Ω` be an algebraic closure of `Q`, and let `E i`
be an algebraic closure of `F i`. A
`TauCeti.CoordinateLift` is a choice of embeddings `E i → Ω` that extend the embeddings `F i → Q`.
Such a choice defines the **specialization map** from the Frobenius–Weil group to the product of the
Weil groups of the `F i`: an element `σ` of degree `n` is sent to the restrictions to the `E i` of
the composites of `σ` with the `(-n i)`-th power of the Frobenius of `Ω`.

When all `F i` are equal to a field `F` with algebraic closure `E`, a specialization of the
geometric generic point of the product to that of the diagonal provides such a choice. Another
choice changes the specialization map by conjugation.

## Main definitions

* `TauCeti.CoordinateLift`: a lift of the coordinate embeddings `F i → Q` to the extensions `E i`.
* `TauCeti.frobeniusWeilGroup.toWeilGroup`: the specialization map to the product of the Weil
  groups.

## Main results

* `TauCeti.CoordinateLift.exists_toRingHom_eq`: two lifts differ by automorphisms of the `E i`.
* `TauCeti.frobeniusWeilGroup.degree_toWeilGroup`: the specialization map preserves degrees.
* `TauCeti.frobeniusWeilGroup.exists_toWeilGroup_eq_conj`: two lifts give specialization maps that
  differ by conjugation.
* `TauCeti.frobeniusWeilGroup.toWeilGroup_bijective`: with one factor, the specialization map is an
  isomorphism onto the Weil group.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719–891, Section 8, Remark 8.18.
-/

public section

open scoped TensorProduct
open PiTensorProduct

namespace TauCeti

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable (k : Type*) [Field k] {ι : Type*} [DecidableEq ι] (F : ι → Type*)
  [∀ i, Field (F i)] [∀ i, Algebra k (F i)] (κ Q Ω : Type*) [Field κ] [Algebra k κ] [Field Q]
  [Algebra ((⨂[k] i, F i) ⊗[k] κ) Q] [Field Ω] [Algebra Q Ω] (E : ι → Type*)
  [∀ i, Field (E i)] [∀ i, Algebra (F i) (E i)]

/-- **A lift of the coordinate embeddings** `F i → Q` to extensions `E i` of `F i` and `Ω` of `Q`.
For algebraic closures and the function field `Q` of a product `∏ i, X i`, this is the datum that a
specialization of geometric points from the generic point of the product to geometric generic points
of the factors provides. -/
@[ext]
structure CoordinateLift where
  /-- The embedding of `E i` in `Ω`. -/
  toRingHom : ∀ i, E i →+* Ω
  /-- The embedding of `E i` extends the embedding of the `i`-th factor `F i` in `Q`. -/
  toRingHom_algebraMap : ∀ i x,
    toRingHom i (algebraMap (F i) (E i) x) = algebraMap Q Ω (coordinateEmbedding k F κ Q i x)

namespace CoordinateLift

attribute [simp] toRingHom_algebraMap

instance [IsAlgClosed Ω] [∀ i, Algebra.IsAlgebraic (F i) (E i)] :
    Nonempty (CoordinateLift k F κ Q Ω E) := by
  have h (i : ι) : ∃ f : E i →+* Ω, ∀ x,
      f (algebraMap (F i) (E i) x) = algebraMap Q Ω (coordinateEmbedding k F κ Q i x) := by
    let _ : Algebra (F i) Ω := ((algebraMap Q Ω).comp (coordinateEmbedding k F κ Q i)).toAlgebra
    exact ⟨(IsAlgClosed.lift : E i →ₐ[F i] Ω), fun x ↦ by
      rw [RingHom.coe_coe, AlgHom.commutes, RingHom.algebraMap_toAlgebra, RingHom.comp_apply]⟩
  choose f hf using h
  exact ⟨⟨f, hf⟩⟩

variable {k F κ Q Ω E}

/-- Any two lifts of the coordinate embeddings to normal extensions `E i` of `F i` differ by
automorphisms of the `E i` over `F i`. -/
theorem exists_toRingHom_eq [∀ i, Normal (F i) (E i)] (L L' : CoordinateLift k F κ Q Ω E) :
    ∃ δ : ∀ i, E i ≃ₐ[F i] E i, ∀ i y, L'.toRingHom i y = L.toRingHom i (δ i y) := by
  have h (i : ι) : ∃ δ : E i ≃ₐ[F i] E i, ∀ y, L'.toRingHom i y = L.toRingHom i (δ y) := by
    let _ : Algebra (F i) Ω := ((algebraMap Q Ω).comp (coordinateEmbedding k F κ Q i)).toAlgebra
    have hL (L : CoordinateLift k F κ Q Ω E) : ∃ f : E i →ₐ[F i] Ω, ∀ y, f y = L.toRingHom i y :=
      ⟨{ L.toRingHom i with commutes' := fun x ↦ by simp [RingHom.algebraMap_toAlgebra] },
        fun _ ↦ by simp⟩
    obtain ⟨⟨f, hf⟩, g, hg⟩ := And.intro (hL L) (hL L')
    obtain ⟨δ, rfl⟩ := f.exists_comp_eq_of_normal g
    exact ⟨δ, fun y ↦ by rw [← hf, ← hg, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]⟩
  exact ⟨fun i ↦ (h i).choose, fun i ↦ (h i).choose_spec⟩

section Constants

variable [Algebra κ Q] [IsScalarTower κ ((⨂[k] i, F i) ⊗[k] κ) Q] [Algebra κ Ω]
  [IsScalarTower κ Q Ω] [∀ i, Algebra k (E i)] [∀ i, IsScalarTower k (F i) (E i)]

/-- A lift of the coordinate embeddings agrees on `k` with the embedding of `κ`. -/
theorem toRingHom_algebraMap_base (L : CoordinateLift k F κ Q Ω E) (i : ι) (a : k) :
    L.toRingHom i (algebraMap k (E i) a) = algebraMap κ Ω (algebraMap k κ a) := by
  rw [IsScalarTower.algebraMap_apply k (F i) (E i), toRingHom_algebraMap,
    coordinateEmbedding_algebraMap, ← IsScalarTower.algebraMap_apply]

/-- If `κ` is algebraically closed, then the elements of `E i` algebraic over `k` are sent to
`κ`. -/
theorem exists_algebraMap_eq_toRingHom [IsAlgClosed κ] (L : CoordinateLift k F κ Q Ω E) (i : ι)
    (c : algebraicClosure k (E i)) : ∃ a : κ, algebraMap κ Ω a = L.toRingHom i c := by
  have h : IsIntegral κ (L.toRingHom i c) :=
    (mem_algebraicClosure_iff.1 c.property).isIntegral.map_of_comp_eq (algebraMap k κ)
      (L.toRingHom i) <| RingHom.ext fun a ↦ (L.toRingHom_algebraMap_base i a).symm
  exact RingHom.mem_range.1 (IsAlgClosed.isIntegral_iff_mem_range.1 h)

/-- If `E i` is algebraically closed and `κ` is algebraic over `k`, then every element of `κ` is the
image of an element of `E i` algebraic over `k`. -/
theorem exists_toRingHom_eq_algebraMap [Algebra.IsAlgebraic k κ] (L : CoordinateLift k F κ Q Ω E)
    (i : ι) [IsAlgClosed (E i)] (a : κ) :
    ∃ c : algebraicClosure k (E i), L.toRingHom i c = algebraMap κ Ω a := by
  have := (algebraicClosure.isAlgClosure k (E i)).isAlgClosed
  let f : algebraicClosure k (E i) →+* Ω := (L.toRingHom i).comp (algebraMap _ (E i))
  let _ : Algebra (algebraicClosure k (E i)) Ω := f.toAlgebra
  have h : IsIntegral (algebraicClosure k (E i)) (algebraMap κ Ω a) :=
    (Algebra.IsIntegral.isIntegral (R := k) a).map_of_comp_eq
      (algebraMap k (algebraicClosure k (E i))) (algebraMap κ Ω) <| RingHom.ext fun b ↦ by
        simp only [RingHom.algebraMap_toAlgebra, f, RingHom.comp_apply,
          ← IsScalarTower.algebraMap_apply, L.toRingHom_algebraMap_base]
  obtain ⟨c, hc⟩ := RingHom.mem_range.1 (IsAlgClosed.isIntegral_iff_mem_range.1 h)
  exact ⟨c, by rw [← hc, RingHom.algebraMap_toAlgebra, RingHom.comp_apply,
    IntermediateField.algebraMap_apply]⟩

/-- With one factor and `κ` algebraic over `k`, a lift of the coordinate embedding to an
algebraically closed extension `E i` is surjective onto every algebraic extension `Ω` of `Q`. -/
theorem toRingHom_surjective [Subsingleton ι] [IsFractionRing ((⨂[k] i, F i) ⊗[k] κ) Q]
    [Algebra.IsAlgebraic k κ] [Algebra.IsAlgebraic Q Ω] (L : CoordinateLift k F κ Q Ω E) (i : ι)
    [IsAlgClosed (E i)] : Function.Surjective (L.toRingHom i) := by
  have hS : (L.toRingHom i).fieldRange.comap (algebraMap Q Ω) = ⊤ := by
    refine subfield_eq_top_of_coordinateEmbedding_mem (k := k) (F := F) (κ := κ)
      (fun a ↦ Subfield.mem_comap.2 <| RingHom.mem_fieldRange.2 ?_)
      fun j x ↦ Subfield.mem_comap.2 <| RingHom.mem_fieldRange.2 ?_
    · obtain ⟨c, hc⟩ := L.exists_toRingHom_eq_algebraMap i a
      exact ⟨c, hc.trans (IsScalarTower.algebraMap_apply κ Q Ω a)⟩
    · obtain rfl := Subsingleton.elim i j
      exact ⟨algebraMap (F i) (E i) x, L.toRingHom_algebraMap i x⟩
  -- The embedding of `Q` in `Ω` factors through `E i`, so `Ω` is integral over `E i`.
  have hQ (y : Q) : algebraMap Q Ω y ∈ (L.toRingHom i).fieldRange :=
    Subfield.mem_comap.1 (hS.ge (Subfield.mem_top y))
  let g : Q →+* E i := (L.toRingHom i).rangeRestrictFieldEquiv.symm.toRingHom.comp
    ((algebraMap Q Ω).codRestrict _ hQ)
  have hg : (L.toRingHom i).comp g = algebraMap Q Ω := RingHom.ext fun y ↦ by simp [g]
  refine (IsAlgClosed.ringHom_bijective_of_isIntegral _ (.tower_top g _ ?_)).2
  rw [hg]
  exact algebraMap_isIntegral_iff.2 inferInstance

end Constants

/-- A lift of the coordinate embeddings sends the powers of the Frobenius of the constants of `E i`
to powers of the Frobenius of `Ω`. -/
private theorem toRingHom_zpow [Fintype k] [PerfectField Ω] [Algebra κ Ω] [∀ i, Algebra k (E i)]
    (L : CoordinateLift k F κ Q Ω E) (i : ι) (n : ℤ) (c : algebraicClosure k (E i)) : L.toRingHom i
      ((FiniteField.frobeniusAlgEquivOfAlgebraic k (algebraicClosure k (E i)) ^ n) c) =
        (FiniteField.frobeniusAlgEquivFieldRange k κ Ω ^ n) (L.toRingHom i c) := by
  simpa only [RingHom.comp_apply, IntermediateField.algebraMap_apply] using
    FiniteField.map_zpow_apply_of_forall_apply_eq_pow
      (FiniteField.frobeniusAlgEquivOfAlgebraic_apply k (algebraicClosure k (E i)))
      (FiniteField.frobeniusAlgEquivFieldRange_apply k κ Ω)
      ((L.toRingHom i).comp (algebraMap (algebraicClosure k (E i)) (E i))) n c

end CoordinateLift

/-! ### The specialization map -/

namespace frobeniusWeilGroup

variable {k F κ Q Ω E} [Fintype k] [IsFractionRing ((⨂[k] i, F i) ⊗[k] κ) Q]
  [Algebra κ Q] [IsScalarTower κ ((⨂[k] i, F i) ⊗[k] κ) Q]
  [Algebra κ Ω] [IsScalarTower κ Q Ω] [PerfectField Ω]
  [∀ i, Infinite (F i)] [∀ i, Normal (F i) (E i)]

section Finite

variable [Finite ι]

/-- The composite of a lift of the coordinate embeddings with an element `σ` of the Frobenius–Weil
group, corrected by powers of the Frobenius of `Ω`, is again a lift. -/
private noncomputable def twist (L : CoordinateLift k F κ Q Ω E)
    (σ : frobeniusWeilGroup k F κ Q Ω) : CoordinateLift k F κ Q Ω E where
  toRingHom i := (((FiniteField.frobeniusAlgEquivFieldRange k κ Ω ^
    (-(degree k F κ Q Ω σ i).toAdd) : Ω ≃ₐ[(algebraMap k κ).fieldRange] Ω) : Ω →+* Ω).comp
      ((σ : Ω ≃ₐ[κ] Ω) : Ω →+* Ω)).comp (L.toRingHom i)
  toRingHom_algebraMap i x := by
    simp only [RingHom.comp_apply, RingHom.coe_coe, L.toRingHom_algebraMap]
    rw [hasPartialFrobeniusDegree_iff.1 (hasPartialFrobeniusDegree_degree σ)]
    simp

/-- The restriction to `E i` of an element of the Frobenius–Weil group, corrected by a power of the
Frobenius of `Ω`. -/
private noncomputable def restrict (L : CoordinateLift k F κ Q Ω E) (i : ι)
    (σ : frobeniusWeilGroup k F κ Q Ω) : E i ≃ₐ[F i] E i :=
  (L.exists_toRingHom_eq (twist L σ)).choose i

private theorem toRingHom_restrict (L : CoordinateLift k F κ Q Ω E) (i : ι)
    (σ : frobeniusWeilGroup k F κ Q Ω) (y : E i) : L.toRingHom i (restrict L i σ y) =
      (FiniteField.frobeniusAlgEquivFieldRange k κ Ω ^ (-(degree k F κ Q Ω σ i).toAdd))
        ((σ : Ω ≃ₐ[κ] Ω) (L.toRingHom i y)) := by
  rw [restrict, ← (L.exists_toRingHom_eq (twist L σ)).choose_spec, twist]
  simp only [RingHom.comp_apply, RingHom.coe_coe]

private theorem restrict_mul (L : CoordinateLift k F κ Q Ω E) (i : ι)
    (σ τ : frobeniusWeilGroup k F κ Q Ω) :
    restrict L i (σ * τ) = restrict L i σ * restrict L i τ := by
  refine AlgEquiv.ext fun y ↦ (L.toRingHom i).injective ?_
  -- The powers of the Frobenius of `Ω` commute with `σ`.
  have h := FiniteField.map_zpow_apply_of_forall_apply_eq_pow
    (FiniteField.frobeniusAlgEquivFieldRange_apply k κ Ω)
    (FiniteField.frobeniusAlgEquivFieldRange_apply k κ Ω) (σ : Ω ≃ₐ[κ] Ω)
  simp only [AlgEquiv.mul_apply, toRingHom_restrict, h, map_mul, Subgroup.coe_mul, Pi.mul_apply,
    toAdd_mul, neg_add, zpow_add]

variable [IsAlgClosed κ] [∀ i, Algebra k (E i)] [∀ i, IsScalarTower k (F i) (E i)]

private theorem hasWeilDegree_restrict (L : CoordinateLift k F κ Q Ω E) (i : ι)
    (σ : frobeniusWeilGroup k F κ Q Ω) :
    HasWeilDegree k (restrict L i σ) (degree k F κ Q Ω σ i) := by
  refine hasWeilDegree_def.2 fun c ↦ (L.toRingHom i).injective ?_
  obtain ⟨a, ha⟩ := L.exists_algebraMap_eq_toRingHom i c
  rw [toRingHom_restrict, ← ha, AlgEquiv.commutes, ha, L.toRingHom_zpow]

/-- **The specialization map** from the Frobenius–Weil group to the product of the Weil groups of
the factors. It depends on the lift `L` of the coordinate embeddings. The `i`-th component of the
image of `σ` is the restriction to `E i` of the composite of `σ` and the `(-n)`-th power of the
Frobenius of `Ω`, for `n` the degree of `σ` at `i`. The field `κ` is assumed algebraically closed,
so that the constants of `E i` are sent to `κ`. -/
noncomputable def toWeilGroup (L : CoordinateLift k F κ Q Ω E) :
    frobeniusWeilGroup k F κ Q Ω →* ∀ i, weilGroup k (F i) (E i) :=
  .mk' (fun σ i ↦ ⟨restrict L i σ, (hasWeilDegree_restrict L i σ).mem_weilGroup⟩)
    fun σ τ ↦ funext fun i ↦ Subtype.ext (restrict_mul L i σ τ)

private theorem coe_toWeilGroup (L : CoordinateLift k F κ Q Ω E) (σ : frobeniusWeilGroup k F κ Q Ω)
    (i : ι) : (toWeilGroup L σ i : E i ≃ₐ[F i] E i) = restrict L i σ := by
  rw [toWeilGroup, MonoidHom.mk'_apply]

/-- The characterization of the specialization map. -/
@[simp]
theorem toRingHom_toWeilGroup (L : CoordinateLift k F κ Q Ω E) (σ : frobeniusWeilGroup k F κ Q Ω)
    (i : ι) (y : E i) :
    L.toRingHom i ((toWeilGroup L σ i : E i ≃ₐ[F i] E i) y) =
      (FiniteField.frobeniusAlgEquivFieldRange k κ Ω ^ (-(degree k F κ Q Ω σ i).toAdd))
        ((σ : Ω ≃ₐ[κ] Ω) (L.toRingHom i y)) := by
  rw [coe_toWeilGroup, toRingHom_restrict]

/-- The specialization map preserves degrees: the Weil degree of the `i`-th component of the image
of `σ` is the `i`-th coordinate of the degree of `σ`. -/
theorem hasWeilDegree_toWeilGroup (L : CoordinateLift k F κ Q Ω E)
    (σ : frobeniusWeilGroup k F κ Q Ω) (i : ι) :
    HasWeilDegree k (toWeilGroup L σ i : E i ≃ₐ[F i] E i) (degree k F κ Q Ω σ i) := by
  rw [coe_toWeilGroup]
  exact hasWeilDegree_restrict L i σ

/-- The specialization map preserves degrees, in terms of the degree maps. -/
@[simp]
theorem degree_toWeilGroup (L : CoordinateLift k F κ Q Ω E) (σ : frobeniusWeilGroup k F κ Q Ω)
    (i : ι) [Infinite (algebraicClosure k (E i))] :
    weilGroup.degree k (F i) (E i) (toWeilGroup L σ i) = degree k F κ Q Ω σ i :=
  weilGroup.degree_eq_iff.2 (hasWeilDegree_toWeilGroup L σ i)

/-- The kernel of the specialization map lies in the geometric Galois group. -/
theorem ker_toWeilGroup_le_range_ofGeometric (L : CoordinateLift k F κ Q Ω E)
    [∀ i, Infinite (algebraicClosure k (E i))] :
    (toWeilGroup L).ker ≤ (ofGeometric k F κ Q Ω).range := fun σ hσ ↦ by
  rw [range_ofGeometric, MonoidHom.mem_ker]
  exact funext fun i ↦ by rw [← degree_toWeilGroup L, MonoidHom.mem_ker.1 hσ]; simp

/-- **Dependence on the specialization**: two lifts of the coordinate embeddings give specialization
maps that differ by conjugation by automorphisms of the `E i` over `F i`. -/
theorem exists_toWeilGroup_eq_conj (L L' : CoordinateLift k F κ Q Ω E) :
    ∃ δ : ∀ i, E i ≃ₐ[F i] E i, ∀ (σ : frobeniusWeilGroup k F κ Q Ω) i,
      (toWeilGroup L' σ i : E i ≃ₐ[F i] E i) = (δ i)⁻¹ * toWeilGroup L σ i * δ i := by
  obtain ⟨δ, hδ⟩ := L.exists_toRingHom_eq L'
  refine ⟨δ, fun σ i ↦ ?_⟩
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  refine AlgEquiv.ext fun y ↦ (L.toRingHom i).injective ?_
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← hδ, toRingHom_toWeilGroup, toRingHom_toWeilGroup,
    hδ]

end Finite

section OneFactor

variable [IsAlgClosed κ] [∀ i, Algebra k (E i)] [∀ i, IsScalarTower k (F i) (E i)] [Unique ι]
  [IsAlgClosed (E default)] [Algebra.IsAlgebraic k κ] [Algebra.IsAlgebraic Q Ω]

private theorem exists_toWeilGroup_eq (L : CoordinateLift k F κ Q Ω E)
    (τ : weilGroup k (F default) (E default)) :
    ∃ σ : frobeniusWeilGroup k F κ Q Ω, toWeilGroup L σ default = τ := by
  set φ := FiniteField.frobeniusAlgEquivFieldRange k κ Ω
  obtain ⟨⟨τ, hτ⟩, n, hn⟩ := τ, mem_weilGroup_iff.1 τ.property
  -- Transport `τ` to `Ω` along `L`, and correct it by the `n`-th power of the Frobenius.
  let e : E default ≃+* Ω := .ofBijective (L.toRingHom default)
    ⟨(L.toRingHom default).injective, L.toRingHom_surjective default⟩
  let f : Ω ≃+* Ω :=
    (e.symm.trans ((τ : E default ≃+* E default).trans e)).trans (φ ^ n.toAdd).toRingEquiv
  have he (y : E default) : e y = L.toRingHom default y := RingEquiv.ofBijective_apply _ _ y
  have hf (y : E default) : f (L.toRingHom default y) =
      (φ ^ n.toAdd) (L.toRingHom default (τ y)) := by
    simp [f, ← he]
  let σ : Ω ≃ₐ[κ] Ω := .ofCommutes f fun c ↦ by
    obtain ⟨y, hy⟩ := L.exists_toRingHom_eq_algebraMap default c
    rw [← hy, hf, hasWeilDegree_def.1 hn, L.toRingHom_zpow]
    simp [φ]
  have hσf (y : E default) : σ (L.toRingHom default y) =
      (φ ^ n.toAdd) (L.toRingHom default (τ y)) := by rw [← hf, AlgEquiv.ofCommutes_apply]
  have hσ : HasPartialFrobeniusDegree k F Q σ fun _ ↦ n := hasPartialFrobeniusDegree_iff.2
    fun i x ↦ by
      obtain rfl := Unique.eq_default i
      rw [← L.toRingHom_algebraMap, hσf, AlgEquiv.commutes]
  refine ⟨⟨σ, hσ.mem_frobeniusWeilGroup⟩, Subtype.ext <| AlgEquiv.ext fun y ↦
    (L.toRingHom default).injective ?_⟩
  rw [toRingHom_toWeilGroup, degree_eq_iff.2 hσ, hσf]
  simp [φ]

/-- **The case of one factor**: if `E i` is algebraically closed, `κ` is an algebraic closure of `k`
and `Ω` is algebraic over `Q`, then the specialization map is an isomorphism from the Frobenius–Weil
group onto the Weil group. -/
theorem toWeilGroup_bijective (L : CoordinateLift k F κ Q Ω E) :
    Function.Bijective (toWeilGroup L) := by
  refine ⟨fun σ τ h ↦ ?_, fun τ ↦ ?_⟩
  · have := (algebraicClosure.isAlgClosure k (E default)).isAlgClosed
    have hdeg : degree k F κ Q Ω σ default = degree k F κ Q Ω τ default := by
      rw [← degree_toWeilGroup L, h, degree_toWeilGroup]
    refine Subtype.ext <| AlgEquiv.ext fun y ↦ ?_
    obtain ⟨y, rfl⟩ := L.toRingHom_surjective default y
    refine (FiniteField.frobeniusAlgEquivFieldRange k κ Ω ^
      (-(degree k F κ Q Ω σ default).toAdd)).injective ?_
    rw [← toRingHom_toWeilGroup, h, toRingHom_toWeilGroup, hdeg]
  · obtain ⟨σ, hσ⟩ := exists_toWeilGroup_eq L (τ default)
    exact ⟨σ, funext fun i ↦ by obtain rfl := Unique.eq_default i; exact hσ⟩

end OneFactor

end frobeniusWeilGroup

end TauCeti
