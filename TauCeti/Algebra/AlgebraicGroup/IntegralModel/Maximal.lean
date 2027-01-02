/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Minimal
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Iwasawa
public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Topology
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Over
public import TauCeti.Topology.Algebra.Group.Generation.CompactSubgroups
import TauCeti.Algebra.AlgebraicGroup.IntegralModel.CartanDecomposition
import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Torus
import TauCeti.Algebra.AlgebraicGroup.Reductive.Solvable
import TauCeti.NumberTheory.LocalField.Henselian
import TauCeti.Topology.Algebra.ValuativeRel.Integer

/-!
# Maximality of hyperspecial subgroups

Let `O` be a discrete valuation ring with fraction field `K`, and let `𝒢` be a smooth affine model
over `O`, with connected fibres, of an affine group `G` over `K`. Let `λ` be a cocharacter of `𝒢`
over `O` such that `P(λ)` and `P(-λ)` are parabolic subgroups of `𝒢` and the centralizer `Z(λ)` is a
torus over `O`, not necessarily split. This is the situation of a reductive group scheme `𝒢` with a
Borel subgroup `P(λ)`, and then `𝒢(O)` is a hyperspecial subgroup of `G(K)`.

If `O` is henselian with finite residue field, then `𝒢(O)` is maximal among the subgroups of `G(K)`
all of whose elements have bounded powers, where boundedness means that the values of each
coordinate function have a common denominator. This includes the bounded subgroups, so `𝒢(O)` is a
maximal bounded subgroup. In particular, over a nonarchimedean local field, `𝒢(O)` is a maximal
compact subgroup of `G(K)`.

The proof does not use the Bruhat–Tits building. Let `C` be a larger subgroup whose elements have
bounded powers. By the Cartan decomposition an element of `C` is `x z y` with `x` and `y` in `𝒢(O)`
and `z ∈ Z(λ)(K)`. So `z ∈ C` has bounded powers, and a point of a torus over `O` with bounded
powers is integral.

Both parabolicity hypotheses are needed. Let `𝒢 = 𝔾ₘ ⋉ 𝔾ₐ` and let `λ` be the inclusion of `𝔾ₘ`, so
that `P(λ) = 𝒢` and `P(-λ) = Z(λ) = 𝔾ₘ`. For a uniformizer `ϖ` the subgroup `𝒢(O) = Oˣ ⋉ O` is
contained in the bounded subgroup `Oˣ ⋉ ϖ⁻¹ O`.

## Main results

* `TauCeti.IntegralModel.SmoothModel.mem_integralPoints_of_mem_levi_of_forall_pow`: points of
  `Z(λ)(K)` with bounded powers are integral.
* `TauCeti.IntegralModel.SmoothModel.maximal_integralPoints`: `𝒢(O)` is maximal among the subgroups
  whose elements have bounded powers.
* `TauCeti.IntegralModel.SmoothModel.maximal_isCompact_integralPoints`: over a nonarchimedean local
  field, `𝒢(O)` is a maximal compact subgroup.
* `TauCeti.IntegralModel.SmoothModel.comap_mapDomain_integralPoints_eq_generatedByCompactSubgroups`:
  over a nonarchimedean local field, `Z(λ)(K) ∩ 𝒢(O)` is the group of compact elements of `Z(λ)(K)`.

## References

* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local I*, Publ. Math. IHÉS 41 (1972), §3.3 and
  Proposition 4.4.3.
* J. Tits, *Reductive groups over local fields*, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33, Part 1 (1979), §3.2 and §3.8.
-/

public section

open CategoryTheory TauCeti.Cocharacter TauCeti.HopfAlgebra IsLocalRing
open scoped Pointwise TensorProduct nonZeroDivisors

namespace TauCeti.IntegralModel.SmoothModel

universe u

variable {O K : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field K] [Algebra O K] [IsFractionRing O K]

/-- Let `T` be a commutative reductive group over `O`. A point of `T(K)` on whose powers every
function on `T` has bounded denominators comes from `T(O)`. -/
private theorem mem_range_mapValue_of_forall_pow {A : Type u} [CommRing A] [HopfAlgebra O A]
    [Algebra.FiniteType O A] [_root_.Coalgebra.IsCocomm O A]
    (hA : reductiveCommHopfAlgPropertyOver O (.of O A)) {t : WithConv (A →ₐ[O] K)}
    (ht : ∀ a : A, ∃ d : O, d ≠ 0 ∧ ∀ n : ℕ, d • (t ^ n).ofConv a ∈ (algebraMap O K).range) :
    t ∈ (AlgHom.mapValue (H := A) (Algebra.ofId O K)).range := by
  let 𝒯 : SmoothModel O K (FiniteTypeCommHopfAlgCat.baseChange (K := K) (.of O A)) :=
    ⟨.of O A, hA.smooth, Iso.refl _⟩
  have h𝒯 : 𝒯.IsReductive := isReductive_of_reductiveCommHopfAlgPropertyOver hA
  have : _root_.Coalgebra.IsCocomm K
      (FiniteTypeCommHopfAlgCat.baseChange (K := K) (.of O A)).obj :=
    inferInstanceAs (_root_.Coalgebra.IsCocomm K (K ⊗[O] A))
  have hT := h𝒯.genericFiber.torus_of_geometricallySolvable
    (geometricallySolvablePointsCommHopfAlgProperty_of_isCocomm _ _)
  obtain ⟨t, rfl⟩ := 𝒯.restrictPointsMulEquiv.surjective t
  refine 𝒯.restrictPointsMulEquiv_mem_range_iff.mpr <|
    (h𝒯.mem_integralPoints_iff_forall_pow hT).mpr fun h ↦ ?_
  -- Some multiple `c h` is a function on the model.
  obtain ⟨⟨a, c, hc⟩, hca⟩ := IsLocalizedModule.surj O⁰ (TensorProduct.mk O K A 1) h
  obtain ⟨d, hd, hda⟩ := ht a
  refine ⟨d * c, mul_ne_zero hd (nonZeroDivisors.ne_zero hc), fun n ↦ ?_⟩
  have hac : FiniteTypeCommHopfAlgCat.toBialgHom 𝒯.genericFiberIso.hom (1 ⊗ₜ[O] a) =
      algebraMap O K c • h := by
    simpa [𝒯, Submonoid.smul_def] using hca.symm
  have := hda n
  rwa [← map_pow, restrictPointsMulEquiv_apply, hac, map_smul, algebraMap_smul, smul_smul] at this

section Cartan

variable [HenselianLocalRing O] [Finite (ResidueField O)]
  {H : FiniteTypeCommHopfAlgCat.{u, u} K} {𝒢 : SmoothModel O K H}
  {l : 𝒢.coord →ₐc[O] LaurentPolynomial O}
  [_root_.Coalgebra.IsCocomm O (𝒢.coord ⧸ (leviDefiningHopfIdeal l).toIdeal)]

omit [HenselianLocalRing O] [Finite (ResidueField O)] in
/-- Let `λ` be a cocharacter of a smooth model `𝒢` whose centralizer `Z(λ)` is a torus over `O`. A
point of `Z(λ)(K)` is integral for `𝒢` if every function on the generic fibre has bounded
denominators on its powers. -/
theorem mem_integralPoints_of_mem_levi_of_forall_pow
    (hZ : reductiveCommHopfAlgPropertyOver O
      (.of O (𝒢.coord ⧸ (leviDefiningHopfIdeal l).toIdeal)))
    {z : WithConv (H →ₐ[K] K)} (hz : z ∈ levi K (𝒢.genericFiberCocharacter l))
    (hb : ∀ h : H, ∃ d : O, d ≠ 0 ∧ ∀ n : ℕ, d • (z ^ n) h ∈ (algebraMap O K).range) :
    z ∈ 𝒢.integralPoints := by
  rw [← restrictPointsMulEquiv_mem_levi_iff] at hz
  rw [← restrictPointsMulEquiv_mem_range_iff]
  obtain ⟨t, ht⟩ := l.range_mapDomain_mkBialgHom_leviDefiningHopfIdeal.ge hz
  obtain ⟨s, rfl⟩ := mem_range_mapValue_of_forall_pow hZ (t := t) fun a ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨d, hd, h⟩ := hb (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom (1 ⊗ₜ a))
    refine ⟨d, hd, fun n ↦ ?_⟩
    have := h n
    rwa [← restrictPointsMulEquiv_apply, map_pow, ← ht, ← map_pow,
      BialgHom.mapDomain_apply_apply] at this
  exact ⟨BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom _) s,
    ht ▸ (BialgHom.mapDomain_mapValue_apply ..).symm⟩

/-- **Hyperspecial subgroups are maximal bounded subgroups.** Let `𝒢` be a smooth model of `G` with
connected fibres, for instance a reductive model, and `λ` a cocharacter of `𝒢` such that `P(λ)` and
`P(-λ)` are parabolic subgroups of `𝒢` and `Z(λ)` is a torus over `O`. Then `𝒢(O)` is maximal among
the subgroups of `G(K)` on the powers of whose elements every function on `G` has bounded
denominators. -/
theorem maximal_integralPoints (h𝒢 : 𝒢.HasConnectedFibers)
    (hl : HopfIdeal.IsParabolicOver O (.of O 𝒢.coord) (parabolicDefiningHopfIdeal l))
    (hl' : HopfIdeal.IsParabolicOver O (.of O 𝒢.coord)
      (parabolicDefiningHopfIdeal l.oppositeCocharacter))
    (hZ : reductiveCommHopfAlgPropertyOver O
      (.of O (𝒢.coord ⧸ (leviDefiningHopfIdeal l).toIdeal))) :
    Maximal (fun C : Subgroup (WithConv (H →ₐ[K] K)) ↦ ∀ g ∈ C, ∀ h : H, ∃ d : O, d ≠ 0 ∧
      ∀ n : ℕ, d • (g ^ n) h ∈ (algebraMap O K).range) 𝒢.integralPoints := by
  refine ⟨fun g hg h ↦ ?_, fun C hb hC g hg ↦ ?_⟩
  · obtain ⟨d, hd, hdh⟩ := 𝒢.exists_forall_smul_apply_mem_range h
    exact ⟨d, nonZeroDivisors.ne_zero hd, fun n ↦ hdh _ (pow_mem hg n)⟩
  · obtain ⟨_, ⟨x, hx, z, hz, rfl⟩, y, hy, rfl⟩ :=
      (integralPoints_mul_levi_mul_integralPoints_eq_univ h𝒢 hl hl').ge (Set.mem_univ g)
    have hzC : z ∈ C := by
      simpa [mul_assoc] using mul_mem (mul_mem (inv_mem (hC hx)) hg) (inv_mem (hC hy))
    exact mul_mem (mul_mem hx (mem_integralPoints_of_mem_levi_of_forall_pow hZ hz (hb z hzC))) hy

end Cartan

section LocalField

open ValuativeRel
open scoped TauCeti.PointTopology

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {H : FiniteTypeCommHopfAlgCat.{u, u} E}
  {𝒢 : SmoothModel 𝒪[E] E H} {l : 𝒢.coord →ₐc[𝒪[E]] LaurentPolynomial 𝒪[E]}
  [_root_.Coalgebra.IsCocomm 𝒪[E] (𝒢.coord ⧸ (leviDefiningHopfIdeal l).toIdeal)]

/-- Let `Z(λ)` be a torus over `𝒪[E]`. The elements of `Z(λ)(E)` that are integral for `𝒢` form the
subgroup generated by the compact subgroups of `Z(λ)(E)`. -/
theorem comap_mapDomain_integralPoints_eq_generatedByCompactSubgroups
    (hZ : reductiveCommHopfAlgPropertyOver 𝒪[E]
      (.of 𝒪[E] (𝒢.coord ⧸ (leviDefiningHopfIdeal l).toIdeal))) :
    𝒢.integralPoints.comap (BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom (R := E)
      (leviDefiningHopfIdeal (𝒢.genericFiberCocharacter l)).toIdeal)) =
        generatedByCompactSubgroups (WithConv
          (H ⧸ (leviDefiningHopfIdeal (𝒢.genericFiberCocharacter l)).toIdeal →ₐ[E] E)) := by
  let q := Bialgebra.Quotient.mkBialgHom (R := E)
    (leviDefiningHopfIdeal (𝒢.genericFiberCocharacter l)).toIdeal
  refine le_antisymm (Subgroup.le_generatedByCompactSubgroups _ ?_)
    (generatedByCompactSubgroups_le_iff.mpr fun C hC t ht ↦ ?_)
  · exact (BialgHom.isClosedEmbedding_mapDomain_of_surjective (φ := q)
      Ideal.Quotient.mk_surjective).isCompact_preimage
        (𝒢.isCompact_integralPoints (isCompact_range isClosedEmbedding_ofId_integer.continuous))
  · refine mem_integralPoints_of_mem_levi_of_forall_pow hZ ?_ fun h ↦ ?_
    · exact (BialgHom.range_mapDomain_mkBialgHom_leviDefiningHopfIdeal _).le ⟨t, rfl⟩
    · obtain ⟨d, hd, hdh⟩ := hC.exists_forall_smul_apply_mem_range (q h)
      refine ⟨d, hd, fun n ↦ ?_⟩
      rw [← map_pow, BialgHom.mapDomain_apply_apply]
      exact hdh _ (pow_mem ht n)

/-- **Hyperspecial subgroups are maximal compact subgroups.** Let `E` be a nonarchimedean local
field, `𝒢` a smooth model over `𝒪[E]` of an affine group `G`, with connected fibres, for instance a
reductive model, and `λ` a cocharacter of `𝒢` such that `P(λ)` and `P(-λ)` are parabolic subgroups
of `𝒢` and `Z(λ)` is a torus over `𝒪[E]`. Then `𝒢(𝒪[E])` is a maximal compact subgroup of `G(E)`. -/
theorem maximal_isCompact_integralPoints (h𝒢 : 𝒢.HasConnectedFibers)
    (hl : HopfIdeal.IsParabolicOver 𝒪[E] (.of 𝒪[E] 𝒢.coord) (parabolicDefiningHopfIdeal l))
    (hl' : HopfIdeal.IsParabolicOver 𝒪[E] (.of 𝒪[E] 𝒢.coord)
      (parabolicDefiningHopfIdeal l.oppositeCocharacter))
    (hZ : reductiveCommHopfAlgPropertyOver 𝒪[E]
      (.of 𝒪[E] (𝒢.coord ⧸ (leviDefiningHopfIdeal l).toIdeal))) :
    Maximal (fun C : Subgroup (WithConv (H →ₐ[E] E)) ↦ IsCompact (C : Set (WithConv (H →ₐ[E] E))))
      𝒢.integralPoints := by
  refine (maximal_integralPoints h𝒢 hl hl' hZ).mono (fun C hC g hg h ↦ ?_)
    (𝒢.isCompact_integralPoints (isCompact_range isClosedEmbedding_ofId_integer.continuous))
  obtain ⟨d, hd, hdh⟩ := hC.exists_forall_smul_apply_mem_range h
  exact ⟨d, hd, fun n ↦ hdh _ (pow_mem hg n)⟩

end LocalField

end TauCeti.IntegralModel.SmoothModel
