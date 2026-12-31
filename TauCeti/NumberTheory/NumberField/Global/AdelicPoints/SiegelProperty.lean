/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ClosedImmersion
public import TauCeti.NumberTheory.GeometryOfNumbers.RealSiegel.Adelic
public import TauCeti.NumberTheory.GeometryOfNumbers.RealSiegel.Overlap
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Rat.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.GeneralLinear
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Denominator

/-!
# The Siegel property for sets of adelic points over `ℚ`

Let `Σ = Σₙ(u, t)` be the standard Siegel domain in `GLₙ(ℝ)`, with `t > 0`. Let `Ω` be a set in
`GLₙ(𝔸)`, where `𝔸` is the ring of adeles of `ℚ`, such that

* the real components of the elements of `Ω` lie in a finite union of sets `c Σ a` with
  `c ∈ GLₙ(ℚ)` and one fixed `a ∈ GLₙ(ℝ)`;
* the finite components of the elements of `Ω` lie in a compact set of `GLₙ(𝔸_f)`.

Then `γ Ω` meets `Ω` for only finitely many `γ ∈ GLₙ(ℚ)`. The same holds for an affine group `G`
over `ℚ` with a closed immersion into `GLₙ`, for a set `Ω` in `G(𝔸)` and `γ ∈ G(ℚ)`. This is the
finiteness half of the statement that such a set, once its translates by `G(ℚ)` cover `G(𝔸)`, is a
fundamental set. The matrix `a` is there because, for reductive `G`, one first conjugates `G(ℝ)`
into a self-adjoint group.

The main example of such a set `Ω` in `G(𝔸)` is the part of `G(𝔸)` in finitely many translates
`c (Σ a × GLₙ(ℤ̂))`, `c ∈ GLₙ(ℚ)`, of an adelic Siegel domain of `GLₙ`: the finite components of its
elements form a set with compact closure.

The proof separates the two components. If `γ x = y` with `x` and `y` in `Ω`, then the finite
component of `γ` is `y_f x_f⁻¹`, which lies in a compact set, so the denominators of `γ` and `γ⁻¹`
are bounded; and the real components show that `γ c₁ Σ` meets `c₂ Σ` for some `c₁` and `c₂` in a
finite set. Only finitely many rational matrices satisfy both conditions.

## Main declarations

* `TauCeti.AdelicPoints.finite_setOf_map_smul_inter_nonempty`: the Siegel property for `GLₙ(𝔸)`.
* `TauCeti.AdelicPoints.finite_setOf_diagonal_smul_inter_nonempty`: the Siegel property for the
  adelic points of an affine group with a closed immersion into `GLₙ`.
* `TauCeti.AdelicPoints.isCompact_closure_finiteProjection_image_preimage_adelicDomain`: the finite
  components of the points of `G(𝔸)` in finitely many translates of an adelic Siegel domain form a
  set with compact closure.
* `TauCeti.AdelicPoints.finite_setOf_diagonal_smul_preimage_adelicDomain_inter_nonempty`: the Siegel
  property for this part of `G(𝔸)`.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), Theorem 4.5, p. 17.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField Set
open TauCeti.PointTopology TauCeti.RealSiegel
open scoped Pointwise

namespace TauCeti.AdelicPoints

/-- **The Siegel property for `GLₙ(𝔸)`.** Let `Ω` be a set in `GLₙ(𝔸)`. Suppose that the finite
components of its elements lie in a compact set, and that their real components lie in a finite
union of sets `c Σₙ(u, t) a` with `c ∈ GLₙ(ℚ)`, for a fixed `a ∈ GLₙ(ℝ)` and `t > 0`. Then `γ Ω`
meets `Ω` for only finitely many `γ ∈ GLₙ(ℚ)`. -/
theorem finite_setOf_map_smul_inter_nonempty {n : ℕ} {Ω : Set (GL (Fin n) (AdeleRing ℤ ℚ))}
    {C : Set (GL (Fin n) (FiniteAdeleRing ℤ ℚ))} (hC : IsCompact C)
    (hΩC : ∀ x ∈ Ω, GeneralLinearGroup.map
      (RingHom.snd (InfiniteAdeleRing ℚ) (FiniteAdeleRing ℤ ℚ)) x ∈ C)
    {s : Set (GL (Fin n) ℚ)} (hs : s.Finite) (u : ℝ) {t : ℝ} (ht : 0 < t) (a : GL (Fin n) ℝ)
    (hΩs : ∀ x ∈ Ω, ∃ c ∈ s, GeneralLinearGroup.map AdeleRing.ratRealComponent x * a⁻¹ ∈
      GeneralLinearGroup.map (Rat.castHom ℝ) c • RealSiegel.standardDomain n u t) :
    {γ : GL (Fin n) ℚ |
      (GeneralLinearGroup.map (algebraMap ℚ (AdeleRing ℤ ℚ)) γ • Ω ∩ Ω).Nonempty}.Finite := by
  -- the finite component of `γ` lies in the compact set `C C⁻¹`, which bounds its denominators
  obtain ⟨d, hd, hdC⟩ := FiniteAdeleRing.exists_forall_den_dvd_of_isCompact (hC.mul hC.inv)
  refine (hs.biUnion fun c₁ _ ↦ hs.biUnion fun c₂ _ ↦
    RealSiegel.finite_setOf_smul_standardDomain_inter_smul_nonempty d c₁ c₂ u ht).subset ?_
  rintro γ ⟨_, ⟨x, hx, rfl⟩, hy⟩
  obtain ⟨c₁, hc₁, h₁⟩ := hΩs x hx
  obtain ⟨c₂, hc₂, h₂⟩ := hΩs _ hy
  have hfin := hΩC _ hy
  -- the two components of the diagonal image of `γ`
  have hγ : GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing ℚ) (FiniteAdeleRing ℤ ℚ))
      (GeneralLinearGroup.map (algebraMap ℚ (AdeleRing ℤ ℚ)) γ) =
        GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) γ := by
    rw [← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp,
      Subsingleton.elim (RingHom.comp _ _) (algebraMap ℚ (FiniteAdeleRing ℤ ℚ))]
  have hγ' : GeneralLinearGroup.map AdeleRing.ratRealComponent
      (GeneralLinearGroup.map (algebraMap ℚ (AdeleRing ℤ ℚ)) γ) =
        GeneralLinearGroup.map (Rat.castHom ℝ) γ := by
    rw [← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp,
      Subsingleton.elim (RingHom.comp _ _) (Rat.castHom ℝ)]
  simp only [smul_eq_mul, map_mul, hγ, hγ'] at hfin h₂
  obtain ⟨hden, hden'⟩ :=
    hdC γ (by simpa using Set.mul_mem_mul hfin (Set.inv_mem_inv.2 (hΩC x hx)))
  refine Set.mem_biUnion hc₁ (Set.mem_biUnion hc₂ ⟨Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hden,
    Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hden', _, ?_, h₂⟩)
  rw [map_mul, mul_smul, mul_assoc]
  exact Set.smul_mem_smul_set h₁

/-- **The Siegel property for the adelic points of an affine group.** Let `G = Spec H` be an affine
group over `ℚ` with a closed immersion `e` into `GLₙ`, and let `Ω` be a set in `G(𝔸)`. Suppose that
the finite components of its elements lie in a compact set, and that the real components of their
matrices lie in a finite union of sets `c Σₙ(u, t) a` with `c ∈ GLₙ(ℚ)`, for a fixed `a ∈ GLₙ(ℝ)`
and `t > 0`. Then `γ Ω` meets `Ω` for only finitely many `γ ∈ G(ℚ)`. -/
theorem finite_setOf_diagonal_smul_inter_nonempty {H : Type*} [Semiring H] [Bialgebra ℚ H]
    (e : GeneralLinear.ClosedImmersion ℚ H) {Ω : Set (AdelicPoints ℤ ℚ H)}
    {C : Set (FiniteAdelicPoints ℤ ℚ H)} (hC : IsCompact C)
    (hΩC : ∀ x ∈ Ω, finiteProjection ℤ ℚ H x ∈ C)
    {s : Set (GL (Fin e.dim) ℚ)} (hs : s.Finite) (u : ℝ) {t : ℝ} (ht : 0 < t)
    (a : GL (Fin e.dim) ℝ)
    (hΩs : ∀ x ∈ Ω, ∃ c ∈ s,
      GeneralLinearGroup.map AdeleRing.ratRealComponent (e.onPoints (AdeleRing ℤ ℚ) x) * a⁻¹ ∈
        GeneralLinearGroup.map (Rat.castHom ℝ) c • RealSiegel.standardDomain e.dim u t) :
    {γ : WithConv (H →ₐ[ℚ] ℚ) | (diagonal ℤ ℚ H γ • Ω ∩ Ω).Nonempty}.Finite := by
  refine ((finite_setOf_map_smul_inter_nonempty (Ω := e.onPoints (AdeleRing ℤ ℚ) '' Ω)
    (hC.image (e.isEmbedding_onPoints (FiniteAdeleRing ℤ ℚ)).continuous) ?_ hs u ht a
    (Set.forall_mem_image.2 hΩs)).preimage (e.onPoints_injective ℚ).injOn).subset ?_
  · exact Set.forall_mem_image.2 fun x hx ↦ ⟨_, hΩC x hx, (map_snd_onPoints e x).symm⟩
  · rintro γ ⟨_, ⟨x, hx, rfl⟩, hy⟩
    refine ⟨_, ⟨_, ⟨x, hx, rfl⟩, ?_⟩, ⟨_, hy, rfl⟩⟩
    simp only [smul_eq_mul, map_mul, diagonal_def, e.onPoints_mapValue, Algebra.toRingHom_ofId]

variable {H : Type*} [Semiring H] [Bialgebra ℚ H] (e : GeneralLinear.ClosedImmersion ℚ H)

/-- **The finite projection of an adelic Siegel domain is relatively compact.** Let `G = Spec H` be
an affine group over `ℚ` with a closed immersion into `GLₙ`, let `𝔖` be a set in `GLₙ(ℝ)`, and let
`C` be a finite subset of `GLₙ(ℚ)`. The finite components of the points of `G(𝔸)` that lie in the
union of the sets `c (𝔖 × GLₙ(ℤ̂))`, for `c` in `C`, form a set with compact closure. -/
theorem isCompact_closure_finiteProjection_image_preimage_adelicDomain
    {C : Set (GL (Fin e.dim) ℚ)} (hC : C.Finite) (𝔖 : Set (GL (Fin e.dim) ℝ)) :
    IsCompact (closure (finiteProjection ℤ ℚ H '' (e.onPoints (AdeleRing ℤ ℚ) ⁻¹'
      ⋃ c ∈ C, GeneralLinearGroup.map (algebraMap ℚ (AdeleRing ℤ ℚ)) c • adelicDomain 𝔖))) := by
  have := (e.isEmbedding_onPoints (FiniteAdeleRing ℤ ℚ)).t2Space
  refine IsCompact.closure_of_subset ((e.isClosedEmbedding_onPoints
    (FiniteAdeleRing ℤ ℚ)).isCompact_preimage (hC.isCompact_biUnion fun c _ ↦
      (isCompact_range_integralGL (R := ℤ) ℚ (Fin e.dim)).smul
        (GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) c))) ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨c, hc, y, hy, hyx⟩ := mem_iUnion₂.1 hx
  refine mem_iUnion₂.2 ⟨c, hc, _, (mem_adelicDomain_iff.1 hy).2, ?_⟩
  rw [← map_snd_onPoints, ← hyx]
  dsimp only
  rw [smul_eq_mul, smul_eq_mul, map_mul, ← GeneralLinearGroup.map_comp_apply,
    ← GeneralLinearGroup.map_comp, Subsingleton.elim (RingHom.comp _ _)
      (algebraMap ℚ (FiniteAdeleRing ℤ ℚ))]

/-- **The Siegel property for the part of `G(𝔸)` in an adelic Siegel domain.** Let `G = Spec H` be
an affine group over `ℚ` with a closed immersion into `GLₙ`, let `C` be a finite subset of
`GLₙ(ℚ)`, and let `Ω` consist of the points of `G(𝔸)` in the union of the sets
`c (Σₙ(u, t) a × GLₙ(ℤ̂))` for `c` in `C`, with `0 < t`. Then `γ Ω` meets `Ω` for only finitely many
`γ` in `G(ℚ)`. -/
theorem finite_setOf_diagonal_smul_preimage_adelicDomain_inter_nonempty
    {C : Set (GL (Fin e.dim) ℚ)} (hC : C.Finite) (u : ℝ) {t : ℝ} (ht : 0 < t)
    (a : GL (Fin e.dim) ℝ) :
    {γ : WithConv (H →ₐ[ℚ] ℚ) | (diagonal ℤ ℚ H γ • (e.onPoints (AdeleRing ℤ ℚ) ⁻¹' ⋃ c ∈ C,
        GeneralLinearGroup.map (algebraMap ℚ (AdeleRing ℤ ℚ)) c •
          adelicDomain (MulOpposite.op a • standardDomain e.dim u t)) ∩
      e.onPoints (AdeleRing ℤ ℚ) ⁻¹' ⋃ c ∈ C,
        GeneralLinearGroup.map (algebraMap ℚ (AdeleRing ℤ ℚ)) c •
          adelicDomain (MulOpposite.op a • standardDomain e.dim u t)).Nonempty}.Finite := by
  refine finite_setOf_diagonal_smul_inter_nonempty e
    (isCompact_closure_finiteProjection_image_preimage_adelicDomain e hC _)
    (fun x hx ↦ subset_closure (mem_image_of_mem _ hx)) hC u ht a fun x hx ↦ ?_
  obtain ⟨c, hc, y, hy, hyx⟩ := mem_iUnion₂.1 hx
  obtain ⟨⟨s, hs, hsy⟩, -⟩ := mem_adelicDomain_iff.1 hy
  refine ⟨c, hc, s, hs, ?_⟩
  dsimp only at hyx hsy ⊢
  rw [← hyx, smul_eq_mul, smul_eq_mul, map_mul, ← hsy, op_smul_eq_mul, mul_assoc,
    mul_inv_cancel_right, ← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp,
    Subsingleton.elim (RingHom.comp _ _) (Rat.castHom ℝ)]

end TauCeti.AdelicPoints
