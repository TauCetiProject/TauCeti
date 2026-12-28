/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.ParameterScheme.Basic
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.OpenSubgroup
import TauCeti.FieldTheory.KrullTopology
import TauCeti.GroupTheory.Index.Map
import TauCeti.NumberTheory.ClassFieldTheory.Local.Units
import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.Dual

/-!
# The parameter scheme for the multiplicative group is not quasi-compact

Let `K` be a nonarchimedean local field of characteristic zero and residue characteristic `p`, and
let `k` be a nontrivial ring in which `p` is invertible. For the trivial action of the discretized
Weil group on the multiplicative group over `k`, the parameter scheme has infinitely many nonempty
finite-wild strata, so it is not quasi-compact. Its points with values in `B` are the locally
constant characters with values in `Bˣ`.

If the parameter scheme were quasi-compact, then one open subgroup `N` of wild inertia would lie in
the kernel of all these characters. Every character of the absolute Galois group `G_K` with open
kernel occurs, with values in the group algebra over `k` of `ℚ / ℤ`. These characters separate the
points of `G_K^ab`, so the image of `N` in `G_K^ab` would be trivial and the image of wild inertia
finite. But local reciprocity identifies this image with the group of principal units, so it is
infinite (`TauCeti.ClassFieldTheory.infinite_map_mk_wildInertiaSubgroup`).

## Main results

* The parameter scheme for the multiplicative group is not quasi-compact:
  `TauCeti.ClassFieldTheory.WeilDiscretization.not_compactSpace_parameterScheme_multiplicativeGroup`

## References

* J.-P. Serre, *Local Fields*, XV §2 (reciprocity and the upper numbering).
-/

public section

open CategoryTheory ValuativeRel
open TauCeti.CommHopfAlgCat
open scoped LaurentPolynomial

namespace TauCeti.ClassFieldTheory.WeilDiscretization

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {Δ : Subgroup (tameQuotient K)} {k : Type} [CommRing k]

/-- Each character `χ` of `G_K` with open kernel gives a locally constant crossed cocycle of `W_K⁰`,
for the trivial action on `𝔾ₘ`, that is trivial at the same elements as `χ`. Its values lie in the
group algebra over `k` of `ℚ / ℤ`, whose units contain `ℚ / ℤ`. -/
private theorem exists_isLocallyConstant_mem_ker_iff [Nontrivial k]
    (χ : Field.absoluteGaloisGroup K →* Multiplicative (AddCircle (1 : ℚ)))
    (hχ : IsOpen (χ.ker : Set (Field.absoluteGaloisGroup K))) :
    ∃ (B : CommAlgCat.{0} k) (c : CrossedCocycle
      (pointsAction (1 : WeilDiscretization Δ →* Aut (_root_.CommHopfAlgCat.of k k[T;T⁻¹])) B)),
      IsLocallyConstant c ∧ ∀ w, w ∈ c.ker ↔ χ (weilToAbsolute K (toWeil Δ w)) = 1 := by
  let C := Multiplicative (AddCircle (1 : ℚ))
  let f : WeilDiscretization Δ →* WithConv (k[T;T⁻¹] →ₐ[k] MonoidAlgebra k C) :=
    (MultiplicativeGroup.pointsMulEquiv.symm.toMonoidHom.comp
      (MonoidAlgebra.of k C).toHomUnits).comp (χ.comp ((weilToAbsolute K).comp (toWeil Δ)))
  let c : CrossedCocycle
      (pointsAction (1 : WeilDiscretization Δ →* Aut (_root_.CommHopfAlgCat.of k k[T;T⁻¹]))
        (MonoidAlgebra k C)) := .ofMonoidHom f fun γ δ ↦ by simp
  have hc (w) : w ∈ c.ker ↔ χ (weilToAbsolute K (toWeil Δ w)) = 1 := by
    rw [CrossedCocycle.mem_ker, CrossedCocycle.ofMonoidHom_apply]
    refine (EmbeddingLike.map_eq_one_iff (f := MultiplicativeGroup.pointsMulEquiv.symm)).trans ?_
    rw [← Units.val_inj]
    exact (MonoidAlgebra.of_injective (R := k)).eq_iff' (map_one _)
  refine ⟨.of k (MonoidAlgebra k C), c, ?_, hc⟩
  rw [CrossedCocycle.isLocallyConstant_iff_isOpen_ker]
  convert hχ.preimage ((continuous_weilToAbsolute K).comp (continuous_toWeil Δ))
  exact Set.ext hc

/-- **The parameter scheme for `𝔾ₘ` is not quasi-compact.** -/
theorem not_compactSpace_parameterScheme_multiplicativeGroup [CharZero K] [Nontrivial k]
    (hp : IsUnit (ringChar 𝓀[K] : k)) :
    ¬ CompactSpace ↥(parameterScheme (Δ := Δ)
      (1 : WeilDiscretization Δ →* Aut (_root_.CommHopfAlgCat.of k k[T;T⁻¹])) hp).left := by
  have hρ : IsOpen ((1 : WeilDiscretization Δ →*
      Aut (_root_.CommHopfAlgCat.of k k[T;T⁻¹])).ker : Set (WeilDiscretization Δ)) := by simp
  rw [compactSpace_parameterScheme_iff hp hρ]
  rintro ⟨N, hN⟩
  have : NonarchimedeanGroup (Field.absoluteGaloisGroup K) :=
    inferInstanceAs (NonarchimedeanGroup Gal(AlgebraicClosure K/K))
  let q : wildInertiaSubgroup K →* Field.absoluteGaloisGroupAbelianization K :=
    (QuotientGroup.mk' _).comp (wildInertiaSubgroup K).subtype
  -- Every character of `G_K` with open kernel is trivial on `N`, so `N` is trivial in `G_K^ab`.
  have hq : (N : Subgroup (WeilDiscretization Δ)).comap (ofWild Δ) ≤ q.ker := fun σ hσ ↦ by
    refine eq_of_forall_openKerHom_lift_eq fun χ ↦ ?_
    obtain ⟨B, c, hc, hcχ⟩ := exists_isLocallyConstant_mem_ker_iff (k := k) (Δ := Δ) χ.val
      (mem_openKerHom.1 χ.property)
    simpa [q] using (hcχ _).1 (hN B c hc hσ)
  have : ((N : Subgroup (WeilDiscretization Δ)).comap (ofWild Δ)).FiniteIndex :=
    Field.absoluteGaloisGroup.finiteIndex_of_isOpen _ <|
      (Subgroup.isOpen_of_relOpenNormal (isOpen_wildKer hρ) N).preimage
        (isOpenEmbedding_ofWild Δ).continuous
  have hq' : (q.range : Set (Field.absoluteGaloisGroupAbelianization K)).Finite :=
    q.finite_range_of_le_ker hq
  rw [MonoidHom.range_comp, Subgroup.range_subtype] at hq'
  exact (infinite_map_mk_wildInertiaSubgroup K).not_finite hq'.to_subtype

end TauCeti.ClassFieldTheory.WeilDiscretization
