/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Nonsqueezing.MarkedModuli
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The one-marked moduli spaces of the ruling classes of `S² × S²`

Let `S² = OnePoint ℂ` be the Riemann sphere. The homology class of a sphere `u : S² → S² × S²` is
`m A + n B` in the basis of the two ruling classes `A = [S² × pt]` and `B = [pt × S²]`, where
`(m, n)` is the **bidegree** of `u`, the pair of mapping degrees of its components `pr₁ ∘ u` and
`pr₂ ∘ u` for the complex orientation of the sphere. For an almost complex structure `J` on
`S² × S²`, the **one-marked moduli space of bidegree `(m, n)`**
`TauCeti.bidegreeMarkedSphereModuli J m n` consists of the one-marked unparametrized spheres
`[u, z]` (`TauCeti.MarkedUnparametrizedMap`, the quotient of pairs of a nonconstant sphere and a
point by the Möbius group `PSL(2, ℂ)`) represented by a smooth `J`-holomorphic sphere `u` of
bidegree `(m, n)`. The defining conditions do not depend on the representative
(`TauCeti.mk_mem_bidegreeMarkedSphereModuli_iff`), since a Möbius reparametrization preserves
smoothness, pseudoholomorphicity and both degrees. Through the first degree alone these spaces
refine the moduli space `TauCeti.degreeOneMarkedSphereModuli J` used for nonsqueezing, which on
`S² × S²` is the union of the spaces of bidegree `(1, n)` over all `n`
(`TauCeti.degreeOneMarkedSphereModuli_eq_iUnion_bidegreeMarkedSphereModuli`).

For the product `J₀ = i × i` of the complex structures of the two factors, the `J₀`-holomorphic
spheres of class `A` are the horizontal spheres `z ↦ (g • z, w)` and those of class `B` the
vertical spheres `z ↦ (w, g • z)`
(`TauCeti.degree_fst_comp_eq_one_and_degree_snd_comp_eq_zero_iff_exists_smul` and its companion).
So the two moduli spaces are the marked horizontal and vertical leaves
(`TauCeti.bidegreeMarkedSphereModuli_prod_one_zero_eq_range_horizontalLeaf`,
`TauCeti.bidegreeMarkedSphereModuli_prod_zero_one_eq_range_verticalLeaf`), and the one-marked
evaluation map `[u, z] ↦ u z` is a homeomorphism from each onto `S² × S²`
(`TauCeti.bidegreeMarkedSphereModuliOneZeroHomeomorph`,
`TauCeti.bidegreeMarkedSphereModuliZeroOneHomeomorph`), with inverse the identity
parametrization `p ↦ [y ↦ (y, p.2), p.1]`, respectively `p ↦ [y ↦ (p.1, y), p.2]`. Through every
point of `S² × S²` passes exactly one marked sphere of each ruling class, and both moduli spaces
are compact. Forgetting the marked point, two marked spheres of class `A` are the same
unparametrized sphere exactly when their evaluations have the same second coordinate
(`TauCeti.forget_eq_forget_iff_of_mem_bidegreeMarkedSphereModuli_prod_one_zero`), and dually for
class `B`: distinct spheres of one ruling class are distinct leaves. These are the standard seeds
of the two rulings, from which the evaluation maps of the ruling classes are continued to other
tame almost complex structures. The degree `+1` of the evaluation map additionally needs an
orientation of the moduli space, which is not constructed here.

## Main definitions

* `TauCeti.bidegreeMarkedSphereModuli J m n`: the one-marked moduli space of smooth
  `J`-holomorphic spheres in `S² × S²` of bidegree `(m, n)`.
* `TauCeti.bidegreeMarkedSphereModuliOneZeroHomeomorph`,
  `TauCeti.bidegreeMarkedSphereModuliZeroOneHomeomorph`: for the product structure, the evaluation
  homeomorphisms of the moduli spaces of the classes `A` and `B` onto `S² × S²`.

## Main results

* `TauCeti.mk_mem_bidegreeMarkedSphereModuli_iff`: membership of a class is a condition on any of
  its representatives.
* `TauCeti.bidegreeMarkedSphereModuli_prod_one_zero_eq_range_horizontalLeaf`,
  `TauCeti.bidegreeMarkedSphereModuli_prod_zero_one_eq_range_verticalLeaf`: for the product
  structure the moduli spaces of the classes `A` and `B` consist of the marked horizontal and
  vertical leaves.
* `TauCeti.isCompact_bidegreeMarkedSphereModuli_prod_one_zero`,
  `TauCeti.isCompact_bidegreeMarkedSphereModuli_prod_zero_one`: these moduli spaces are compact.

## References

* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Inventiones Mathematicae 82
  (1985), 307–347, §2.4 (the rulings of `S² × S²`).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 9.4 (the rulings of `S² × S²` and the evaluation map
  of the ruling classes).
-/

public section

noncomputable section

open Function Module Matrix
open scoped Manifold ContDiff MatrixGroups TauCeti.ComplexManifold

namespace TauCeti

attribute [local instance] Complex.finrank_real_complex_fact

section Moduli

/-- **The one-marked moduli space of bidegree `(m, n)` in `S² × S²`.** For an almost complex
structure `J` on `S² × S²`, the one-marked unparametrized spheres `[u, z]` represented by a smooth
`J`-holomorphic sphere `u : OnePoint ℂ → S² × S²` whose components `pr₁ ∘ u` and `pr₂ ∘ u` have
mapping degrees `m` and `n`, for the complex orientation of the Riemann sphere. These are the
spheres of the homology class `m A + n B`. -/
def bidegreeMarkedSphereModuli
    (J : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ))
    (m n : ℤ) :
    Set (MarkedUnparametrizedMap PSL(2, ℂ) (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)) :=
  {x | ∃ (u : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)) (z : OnePoint ℂ),
    Quotient.mk _ (u, z) = x ∧ ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ u ∧
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J u ∧
      degree ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        (Prod.fst ∘ u) = m ∧
      degree ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        (Prod.snd ∘ u) = n}

variable {J : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ)}
  {m n : ℤ}

/-- **Membership in the moduli space is a condition on any representative.** The class of a marked
sphere `(u, z)` lies in `bidegreeMarkedSphereModuli J m n` exactly when `u` itself is smooth,
`J`-holomorphic and of bidegree `(m, n)`. -/
theorem mk_mem_bidegreeMarkedSphereModuli_iff
    {u : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)} {z : OnePoint ℂ} :
    Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J m n ↔
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ u ∧
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J u ∧
      degree ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        (Prod.fst ∘ u) = m ∧
      degree ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        (Prod.snd ∘ u) = n := by
  refine ⟨?_, fun h ↦ ⟨u, z, rfl, h⟩⟩
  rintro ⟨v, w, hvw, hv, hhol, hm, hn⟩
  -- The representative `(v, w)` is `g • (u, z)`, so `u = v ∘ (g • ·)`.
  obtain ⟨g, hg⟩ : (v, w) ∈ MulAction.orbit PSL(2, ℂ) (u, z) := Quotient.exact hvw
  have hgu : g • u = v := congrArg Prod.fst hg
  have hu : ⇑u = v ∘ (g • ·) := funext fun y ↦ by
    rw [Function.comp_apply, ← hgu, NonconstantMap.smul_apply_smul]
  rw [hu, ← comp_assoc, ← comp_assoc,
    ProjectiveSpecialLinearGroup.degree_reindex_complexManifoldOrientation_comp_smul _
      (contMDiff_fst.comp hv),
    ProjectiveSpecialLinearGroup.degree_reindex_complexManifoldOrientation_comp_smul _
      (contMDiff_snd.comp hv)]
  exact ⟨hv.comp (contMDiff_const_smul g), hhol.comp (isPseudoholomorphic_ofComplexManifold_iff.2
    ((contMDiff_const_smul (I := 𝓘(ℂ)) (n := ω) g).mdifferentiable (by simp))), hm, hn⟩

/-- **The moduli space of spheres whose first component has degree one** in `S² × S²` is the union
of the moduli spaces of the bidegrees `(1, n)`. -/
theorem degreeOneMarkedSphereModuli_eq_iUnion_bidegreeMarkedSphereModuli :
    degreeOneMarkedSphereModuli J = ⋃ n, bidegreeMarkedSphereModuli J 1 n := by
  ext x
  induction x using Quotient.inductionOn with | h x =>
  obtain ⟨u, z⟩ := x
  simp only [Set.mem_iUnion, mk_mem_degreeOneMarkedSphereModuli_iff,
    mk_mem_bidegreeMarkedSphereModuli_iff, exists_and_left, exists_eq', and_true]

end Moduli

section Product

/-- **The class-`A` spheres of `S² × S²` for the product structure are the horizontal leaves.** For
the product of the complex structures of the two factors, the one-marked moduli space of bidegree
`(1, 0)` consists of the marked horizontal leaves `[y ↦ (y, t), w]`. -/
theorem bidegreeMarkedSphereModuli_prod_one_zero_eq_range_horizontalLeaf :
    bidegreeMarkedSphereModuli ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
      (OnePoint ℂ)).prod (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))) 1 0 =
      Set.range (MarkedUnparametrizedMap.horizontalLeaf PSL(2, ℂ)) := by
  ext x
  induction x using Quotient.inductionOn with | h x =>
  obtain ⟨u, z⟩ := x
  rw [mk_mem_bidegreeMarkedSphereModuli_iff,
    MarkedUnparametrizedMap.mk_mem_range_horizontalLeaf_iff]
  constructor
  · rintro ⟨-, hhol, hdeg⟩
    -- The sphere is `z ↦ (g • z, t)` for some `g ∈ GL(2, ℂ)`, which acts as an element of
    -- `PSL(2, ℂ)`.
    obtain ⟨g, t, hgt⟩ :=
      (degree_fst_comp_eq_one_and_degree_snd_comp_eq_zero_iff_exists_smul hhol).1 hdeg
    obtain ⟨h, hh⟩ := GeneralLinearGroup.exists_psl_forall_smul_eq_smul g
    exact ⟨h, t, fun y ↦ by rw [hh y]; exact congrFun hgt y⟩
  · rintro ⟨h, t, hu⟩
    induction h using QuotientGroup.induction_on with | H s =>
    have hu' : ⇑u = fun y ↦ ((s : GL (Fin 2) ℂ) • y, t) :=
      funext fun y ↦ by rw [hu y, OnePoint.pslMk_smul]
    have hhol := isPseudoholomorphic_smul_prodMk_const
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (s : GL (Fin 2) ℂ) t
    rw [hu']
    exact ⟨contMDiff_smul_prodMk_const _ t, hhol,
      (degree_fst_comp_eq_one_and_degree_snd_comp_eq_zero_iff_exists_smul hhol).2 ⟨_, t, rfl⟩⟩

/-- **The class-`B` spheres of `S² × S²` for the product structure are the vertical leaves.** For
the product of the complex structures of the two factors, the one-marked moduli space of bidegree
`(0, 1)` consists of the marked vertical leaves `[y ↦ (t, y), w]`. -/
theorem bidegreeMarkedSphereModuli_prod_zero_one_eq_range_verticalLeaf :
    bidegreeMarkedSphereModuli ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
      (OnePoint ℂ)).prod (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))) 0 1 =
      Set.range (MarkedUnparametrizedMap.verticalLeaf PSL(2, ℂ)) := by
  ext x
  induction x using Quotient.inductionOn with | h x =>
  obtain ⟨u, z⟩ := x
  rw [mk_mem_bidegreeMarkedSphereModuli_iff,
    MarkedUnparametrizedMap.mk_mem_range_verticalLeaf_iff]
  constructor
  · rintro ⟨-, hhol, hdeg⟩
    -- The sphere is `z ↦ (t, g • z)` for some `g ∈ GL(2, ℂ)`, which acts as an element of
    -- `PSL(2, ℂ)`.
    obtain ⟨t, g, hgt⟩ :=
      (degree_fst_comp_eq_zero_and_degree_snd_comp_eq_one_iff_exists_smul hhol).1 hdeg
    obtain ⟨h, hh⟩ := GeneralLinearGroup.exists_psl_forall_smul_eq_smul g
    exact ⟨t, h, fun y ↦ by rw [hh y]; exact congrFun hgt y⟩
  · rintro ⟨t, h, hu⟩
    induction h using QuotientGroup.induction_on with | H s =>
    have hu' : ⇑u = fun y ↦ (t, (s : GL (Fin 2) ℂ) • y) :=
      funext fun y ↦ by rw [hu y, OnePoint.pslMk_smul]
    have hhol := isPseudoholomorphic_const_prodMk_smul
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) t (s : GL (Fin 2) ℂ)
    rw [hu']
    exact ⟨contMDiff_const_prodMk_smul t _, hhol,
      (degree_fst_comp_eq_zero_and_degree_snd_comp_eq_one_iff_exists_smul hhol).2 ⟨t, _, rfl⟩⟩

/-- **The one-marked evaluation map of the class `A` for the product structure.** For the product of
the complex structures of the two factors, the evaluation `[u, z] ↦ u z` is a homeomorphism from
the one-marked moduli space of bidegree `(1, 0)` onto `S² × S²`, inverse to the identity
parametrization by the marked horizontal leaves: through every point of `S² × S²` passes exactly
one class-`A` sphere. -/
def bidegreeMarkedSphereModuliOneZeroHomeomorph :
    bidegreeMarkedSphereModuli ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
      (OnePoint ℂ)).prod (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))) 1 0 ≃ₜ
      OnePoint ℂ × OnePoint ℂ :=
  (Homeomorph.setCongr bidegreeMarkedSphereModuli_prod_one_zero_eq_range_horizontalLeaf).trans
    (MarkedUnparametrizedMap.rangeHorizontalLeafHomeomorph _ _ _)

@[simp]
theorem bidegreeMarkedSphereModuliOneZeroHomeomorph_apply
    (x : bidegreeMarkedSphereModuli ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
      (OnePoint ℂ)).prod (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))) 1 0) :
    bidegreeMarkedSphereModuliOneZeroHomeomorph x = MarkedUnparametrizedMap.eval x.val :=
  MarkedUnparametrizedMap.rangeHorizontalLeafHomeomorph_apply _

@[simp]
theorem coe_bidegreeMarkedSphereModuliOneZeroHomeomorph_symm_apply
    (p : OnePoint ℂ × OnePoint ℂ) :
    (bidegreeMarkedSphereModuliOneZeroHomeomorph.symm p :
        MarkedUnparametrizedMap PSL(2, ℂ) (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)) =
      MarkedUnparametrizedMap.horizontalLeaf PSL(2, ℂ) p :=
  MarkedUnparametrizedMap.coe_rangeHorizontalLeafHomeomorph_symm_apply p

/-- **The one-marked evaluation map of the class `B` for the product structure.** For the product of
the complex structures of the two factors, the evaluation `[u, z] ↦ u z` is a homeomorphism from
the one-marked moduli space of bidegree `(0, 1)` onto `S² × S²`, inverse to the identity
parametrization by the marked vertical leaves: through every point of `S² × S²` passes exactly one
class-`B` sphere. -/
def bidegreeMarkedSphereModuliZeroOneHomeomorph :
    bidegreeMarkedSphereModuli ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
      (OnePoint ℂ)).prod (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))) 0 1 ≃ₜ
      OnePoint ℂ × OnePoint ℂ :=
  (Homeomorph.setCongr bidegreeMarkedSphereModuli_prod_zero_one_eq_range_verticalLeaf).trans
    (MarkedUnparametrizedMap.rangeVerticalLeafHomeomorph _ _ _)

@[simp]
theorem bidegreeMarkedSphereModuliZeroOneHomeomorph_apply
    (x : bidegreeMarkedSphereModuli ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
      (OnePoint ℂ)).prod (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))) 0 1) :
    bidegreeMarkedSphereModuliZeroOneHomeomorph x = MarkedUnparametrizedMap.eval x.val :=
  MarkedUnparametrizedMap.rangeVerticalLeafHomeomorph_apply _

@[simp]
theorem coe_bidegreeMarkedSphereModuliZeroOneHomeomorph_symm_apply
    (p : OnePoint ℂ × OnePoint ℂ) :
    (bidegreeMarkedSphereModuliZeroOneHomeomorph.symm p :
        MarkedUnparametrizedMap PSL(2, ℂ) (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)) =
      MarkedUnparametrizedMap.verticalLeaf PSL(2, ℂ) p :=
  MarkedUnparametrizedMap.coe_rangeVerticalLeafHomeomorph_symm_apply p

/-- **The class-`A` moduli space of the product structure is compact**, being homeomorphic to
`S² × S²` through the evaluation map. -/
theorem isCompact_bidegreeMarkedSphereModuli_prod_one_zero :
    IsCompact (bidegreeMarkedSphereModuli ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
      (OnePoint ℂ)).prod (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))) 1 0) :=
  isCompact_iff_compactSpace.2 bidegreeMarkedSphereModuliOneZeroHomeomorph.symm.compactSpace

/-- **The class-`B` moduli space of the product structure is compact**, being homeomorphic to
`S² × S²` through the evaluation map. -/
theorem isCompact_bidegreeMarkedSphereModuli_prod_zero_one :
    IsCompact (bidegreeMarkedSphereModuli ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
      (OnePoint ℂ)).prod (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))) 0 1) :=
  isCompact_iff_compactSpace.2 bidegreeMarkedSphereModuliZeroOneHomeomorph.symm.compactSpace

/-- **Distinct class-`A` spheres of the product structure are distinct horizontal leaves.** Two
marked spheres of bidegree `(1, 0)` for the product structure are the same unparametrized sphere
exactly when their evaluations lie on the same horizontal leaf `S² × {t}`. -/
theorem forget_eq_forget_iff_of_mem_bidegreeMarkedSphereModuli_prod_one_zero
    {x y : MarkedUnparametrizedMap PSL(2, ℂ) (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)}
    (hx : x ∈ bidegreeMarkedSphereModuli ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
      (OnePoint ℂ)).prod (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))) 1 0)
    (hy : y ∈ bidegreeMarkedSphereModuli ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
      (OnePoint ℂ)).prod (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))) 1 0) :
    x.forget = y.forget ↔ x.eval.2 = y.eval.2 := by
  rw [bidegreeMarkedSphereModuli_prod_one_zero_eq_range_horizontalLeaf] at hx hy
  obtain ⟨p, rfl⟩ := hx
  obtain ⟨q, rfl⟩ := hy
  rw [MarkedUnparametrizedMap.forget_horizontalLeaf_eq_forget_horizontalLeaf_iff,
    MarkedUnparametrizedMap.eval_horizontalLeaf, MarkedUnparametrizedMap.eval_horizontalLeaf]

/-- **Distinct class-`B` spheres of the product structure are distinct vertical leaves.** Two marked
spheres of bidegree `(0, 1)` for the product structure are the same unparametrized sphere exactly
when their evaluations lie on the same vertical leaf `{t} × S²`. -/
theorem forget_eq_forget_iff_of_mem_bidegreeMarkedSphereModuli_prod_zero_one
    {x y : MarkedUnparametrizedMap PSL(2, ℂ) (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)}
    (hx : x ∈ bidegreeMarkedSphereModuli ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
      (OnePoint ℂ)).prod (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))) 0 1)
    (hy : y ∈ bidegreeMarkedSphereModuli ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
      (OnePoint ℂ)).prod (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))) 0 1) :
    x.forget = y.forget ↔ x.eval.1 = y.eval.1 := by
  rw [bidegreeMarkedSphereModuli_prod_zero_one_eq_range_verticalLeaf] at hx hy
  obtain ⟨p, rfl⟩ := hx
  obtain ⟨q, rfl⟩ := hy
  rw [MarkedUnparametrizedMap.forget_verticalLeaf_eq_forget_verticalLeaf_iff,
    MarkedUnparametrizedMap.eval_verticalLeaf, MarkedUnparametrizedMap.eval_verticalLeaf]

end Product

end TauCeti
