/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Centralizer
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Representability
import TauCeti.Algebra.TensorProduct.MapLinear
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# The centralizer of a homomorphism of affine groups

Let `G = Spec H` be an affine group scheme over a commutative ring `R`, and let `L → G` be a
homomorphism from an affine group scheme `L = Spec C`, given by a morphism `π : H →ₐc[R] C` of
coordinate algebras. Assume that `C` is a projective `R`-module. This file constructs the
centralizer of `L` in `G` as a closed subgroup scheme of `G`, that is, as a Hopf ideal of `H`. The
main case is a closed subgroup `L` of `G`, where `π` is the quotient map of a Hopf ideal. Over a
field each closed subgroup has a projective coordinate algebra.

The defining equations are the contractions, against the linear functionals on `C`, of the
**conjugation defect** of a coordinate `x`. This is the difference between the universal conjugate
of the universal point of `L` by the universal point of `G` and that point itself, written in the
coordinates `H ⊗[R] C`. A point of `G` with values in an algebra `A` kills these contractions
exactly when it commutes with every point of `L` after every extension of `A`.

## Main declarations

* `BialgHom.centralizerDefect`: the conjugation defect of a coordinate, in `H ⊗[R] C`.
* `BialgHom.centralizerHopfIdeal`: the Hopf ideal of the centralizer of `L → G`.
* `BialgHom.centralizerHopfIdeal_toIdeal_fg`: this ideal is finitely generated when `H` is of finite
  type, over any base ring.
* `BialgHom.centralizerHopfIdeal_le_ker_iff`: an algebra-valued point kills the centralizer ideal
  exactly when it commutes with every point of `L` over every extension of its value algebra.
* `BialgHom.mem_centralizerPointsSubgroup_iff`: the same statement for the subgroup of points cut
  out by the centralizer ideal.
* `BialgHom.centralizerHopfIdeal_comp_le`: the centralizer of a composite `L' → L → G` contains the
  centralizer of `L`.
* `BialgHom.centralizerHopfIdeal_comp_eq_of_leftInverse`: the two centralizers agree if the
  coordinate map `ψ` of `L' → L` has an `R`-linear left inverse.
* `BialgHom.centralizerHopfIdeal_le_kerOfSurjective`: a commutative closed subgroup `L` lies in its
  own centralizer.
* `BialgHom.centralizerHopfIdeal_comp_le_kerOfSurjective`: a commutative closed subgroup `L` lies in
  the centralizer of each composite `L' → L → G`.
* `BialgHom.centralizerHopfIdeal_comp_le_ker`: a homomorphism `G → G'` sends the centralizer of `L`
  in `G` into its centralizer in `G'`.
* `BialgHom.centralizerHopfIdeal_comp_le_ker_iff`: for a closed immersion `G → G'`, the centralizer
  in `G` is the inverse image of the centralizer in `G'`.
* `BialgHom.centralizerHopfIdeal_eq_bot_iff_isCentralPoint`: the centralizer of `L → G` is the whole
  group exactly when the coordinate map `π` is a central point of `G`.
* `BialgHom.centralizerHopfIdeal_eq_bot_iff_isCentral`: the centralizer of a closed subgroup is the
  whole group exactly when the subgroup is central.
* `BialgHom.centralizerHopfIdeal_le_ker_iff_comp_pointConjugationAlgHom_eq`: a rational point lies
  in the centralizer exactly when conjugation by it fixes `π`.
* `TauCeti.HopfIdeal.mem_centralizerPoints_iff_centralizerHopfIdeal_le_ker`: for a closed subgroup,
  the rational points of the centralizer are `TauCeti.HopfIdeal.centralizerPoints`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §1.k.
* SGA 3, Exposé VI_B, Corollaire 6.2.5 (i).
-/

public section

open TensorProduct WithConv

namespace BialgHom

open TauCeti

universe u v w x y

variable {R : Type u} {H : Type v} {C : Type w}
variable [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing C] [Bialgebra R C]

/-! ## The conjugation defect -/

section Defect

variable (π : H →ₐc[R] C)

/-- The conjugation defect of a coordinate `x`: in the coordinates `H ⊗[R] C` of `G × L`,
the difference between the conjugate of the universal point of `L` by the universal point of
`G` and the universal point of `L` itself. The first tensor factor is the conjugating variable
of `G`, the second the conjugated variable of `L`. -/
noncomputable def centralizerDefect (x : H) : H ⊗[R] C :=
  Algebra.TensorProduct.map (AlgHom.id R H) π.toAlgHom
      (HopfAlgebra.conjugationAlgHom (R := R) (H := H) x) -
    1 ⊗ₜ[R] π x

/-- The defining formula of the conjugation defect. This is the public interface to the
definition, whose body is not exposed outside this module. -/
theorem centralizerDefect_def (x : H) :
    centralizerDefect π x =
      Algebra.TensorProduct.map (AlgHom.id R H) π.toAlgHom
          (HopfAlgebra.conjugationAlgHom (R := R) (H := H) x) -
        1 ⊗ₜ[R] π x := by
  rfl

/-- Evaluate the conjugation defect of `x` at an `A`-valued point `g` of `G`, and then along an
algebra map `ψ` out of `A ⊗[R] C`. The result is the difference `(g' t g'⁻¹)(x) - t(x)` of the
values of two points at the coordinate `x`. Here `g'` is `g` pushed along `ψ`, and `t` is the image
in `G` of the point of `L` carried by `ψ`. -/
theorem apply_map_centralizerDefect {A : Type x} {B : Type y} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] (g : WithConv (H →ₐ[R] A))
    (ψ : A ⊗[R] C →ₐ[R] B) (x : H) :
    ψ (Algebra.TensorProduct.map g.ofConv (AlgHom.id R C)
        (centralizerDefect π x)) =
      (AlgHom.mapValue (ψ.comp Algebra.TensorProduct.includeLeft) g *
          BialgHom.mapDomain π (toConv (ψ.comp Algebra.TensorProduct.includeRight)) *
          (AlgHom.mapValue (ψ.comp Algebra.TensorProduct.includeLeft) g)⁻¹).ofConv x -
        (BialgHom.mapDomain π (toConv (ψ.comp Algebra.TensorProduct.includeRight))).ofConv x := by
  have hcomp : (ψ.comp (Algebra.TensorProduct.map g.ofConv (AlgHom.id R C))).comp
      (Algebra.TensorProduct.map (AlgHom.id R H) π.toAlgHom) =
      Algebra.TensorProduct.productMap
        (AlgHom.mapValue (ψ.comp Algebra.TensorProduct.includeLeft) g).ofConv
        (BialgHom.mapDomain π (toConv (ψ.comp Algebra.TensorProduct.includeRight))).ofConv := by
    refine Algebra.TensorProduct.ext ?_ ?_ <;> ext h <;>
      simp [AlgHom.mapValue_apply, BialgHom.mapDomain_apply, ← Algebra.TensorProduct.one_def]
  rw [centralizerDefect, map_sub, map_sub, ← AlgHom.comp_apply, ← AlgHom.comp_apply, hcomp,
    ← AlgHom.comp_apply, HopfAlgebra.productMap_comp_conjugationAlgHom]
  congr 1
  simp [BialgHom.mapDomain_apply]

end Defect

/-! ## The centralizer as a closed subgroup scheme -/

variable [Module.Projective R C] (π : H →ₐc[R] C)

omit [Module.Projective R C] in
/-- The ideal generated by the contractions of all conjugation defects against the linear
functionals on `C`. -/
private noncomputable def centralizerIdeal : Ideal H :=
  Ideal.span (Set.range fun p : H × Module.Dual R C ↦
    LinearMap.tensorComponent p.2 (centralizerDefect π p.1))

/-- A point kills the contraction ideal exactly when it kills every conjugation defect. -/
private theorem centralizerIdeal_le_ker_iff {A : Type x} [CommRing A] [Algebra R A]
    (g : H →ₐ[R] A) :
    centralizerIdeal π ≤ RingHom.ker (g : H →+* A) ↔
      ∀ x, Algebra.TensorProduct.map g (AlgHom.id R C) (centralizerDefect π x) = 0 := by
  rw [centralizerIdeal, Ideal.span_le]
  simp only [Set.range_subset_iff, Prod.forall, SetLike.mem_coe, RingHom.mem_ker,
    RingHom.coe_coe]
  refine forall_congr' fun x ↦ ?_
  rw [Algebra.TensorProduct.map_apply_eq_map, AlgHom.toLinearMap_id,
    TensorProduct.map_eq_zero_iff_forall_tensorComponent]
  simp only [AlgHom.toLinearMap_apply]

/-- The points of `G` killing the centralizer ideal are detected by commutation with the point of
`L` carried by any injective algebra map `ψ` out of `A ⊗[R] C`. -/
private theorem centralizerIdeal_le_ker_iff_commute_of_injective {A : Type x} {B : Type y}
    [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] (g : WithConv (H →ₐ[R] A))
    (ψ : A ⊗[R] C →ₐ[R] B) (hψ : Function.Injective ψ) :
    centralizerIdeal π ≤ RingHom.ker (g.ofConv : H →+* A) ↔
      Commute (AlgHom.mapValue (ψ.comp Algebra.TensorProduct.includeLeft) g)
        (BialgHom.mapDomain π (toConv (ψ.comp Algebra.TensorProduct.includeRight))) := by
  rw [centralizerIdeal_le_ker_iff, commute_iff_eq, ← mul_inv_eq_iff_eq_mul]
  simp_rw [← map_eq_zero_iff ψ hψ, apply_map_centralizerDefect, sub_eq_zero]
  exact ⟨fun h ↦ ofConv_injective (AlgHom.ext h), fun h x ↦ by rw [h]⟩

/-- **The centralizer of a homomorphism `L → G`, as a Hopf ideal.** Its quotient represents
the points of `G` commuting with every point of `L`. The ideal is generated by the contractions
of the conjugation defects; it is a Hopf ideal because the points killing it form a subgroup
over every value algebra. -/
noncomputable def centralizerHopfIdeal : HopfIdeal R H :=
  HopfIdeal.ofIdealOfPointsSubgroup (centralizerIdeal π)
    (fun A ↦ (Subgroup.centralizer
        {BialgHom.mapDomain π (toConv (Algebra.TensorProduct.includeRight :
          C →ₐ[R] A ⊗[R] C))}).comap
      (AlgHom.mapValue (H := H) (Algebra.TensorProduct.includeLeft (R := R) (S := R))))
    fun A g ↦ by
      rw [Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff,
        centralizerIdeal_le_ker_iff_commute_of_injective π g (AlgHom.id R _)
          Function.injective_id]
      simp only [AlgHom.id_comp]

/-- A point kills the centralizer ideal exactly when it kills every conjugation defect. -/
theorem centralizerHopfIdeal_le_ker_iff_map_centralizerDefect_eq_zero {A : Type x} [CommRing A]
    [Algebra R A] (g : H →ₐ[R] A) :
    (centralizerHopfIdeal π).toIdeal ≤ RingHom.ker (g : H →+* A) ↔
      ∀ x, Algebra.TensorProduct.map g (AlgHom.id R C) (centralizerDefect π x) = 0 := by
  rw [centralizerHopfIdeal, HopfIdeal.ofIdealOfPointsSubgroup_toIdeal, centralizerIdeal_le_ker_iff]

/-- The centralizer ideal is generated by the contractions of the conjugation defects against the
linear functionals on `C`. -/
theorem centralizerHopfIdeal_toIdeal_eq_span_tensorComponent :
    (centralizerHopfIdeal π).toIdeal =
      Ideal.span (Set.range fun p : H × Module.Dual R C ↦
        LinearMap.tensorComponent p.2 (centralizerDefect π p.1)) :=
  HopfIdeal.ofIdealOfPointsSubgroup_toIdeal _ _ _

/-- **The centralizer ideal is finitely generated when `H` is of finite type**, over any base
ring: finitely many contractions of the conjugation defects of finitely many algebra generators of
`H` already generate it. -/
theorem centralizerHopfIdeal_toIdeal_fg [Algebra.FiniteType R H] :
    (centralizerHopfIdeal π).toIdeal.FG := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := H)
  -- An ideal that contains the contractions of the defects of the generators contains the ideal of
  -- the centralizer, because a defect is the difference of the values of two algebra maps.
  have key (I : Ideal H) (hI : ∀ x ∈ s, TensorProduct.map (Ideal.Quotient.mkₐ R I).toLinearMap
      (LinearMap.id : C →ₗ[R] C) (centralizerDefect π x) = 0) :
      (centralizerHopfIdeal π).toIdeal ≤ I := by
    let φ := Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R I) (AlgHom.id R C)
    let F := (Algebra.TensorProduct.map (AlgHom.id R H) π.toAlgHom).comp
      (HopfAlgebra.conjugationAlgHom (R := R) (H := H))
    let G := (Algebra.TensorProduct.includeRight (R := R) (A := H)).comp π.toAlgHom
    have hdef (x : H) : φ (centralizerDefect π x) = φ.comp F x - φ.comp G x := by
      simp only [centralizerDefect_def, map_sub, F, G, AlgHom.comp_apply,
        Algebra.TensorProduct.includeRight_apply, BialgHom.coe_toAlgHom]
    have hFG : φ.comp F = φ.comp G := AlgHom.ext_of_adjoin_eq_top hs fun x hx ↦ by
      rw [← sub_eq_zero, ← hdef, Algebra.TensorProduct.map_apply_eq_map, AlgHom.toLinearMap_id]
      exact hI x hx
    rw [← Ideal.Quotient.mkₐ_ker R I]
    exact (centralizerHopfIdeal_le_ker_iff_map_centralizerDefect_eq_zero π _).mpr fun x ↦ by
      rw [hdef, hFG, sub_self]
  choose F hF using fun x : H ↦
    TensorProduct.exists_finset_forall_tensorComponent_eq_zero_imp_map_eq_zero
      (centralizerDefect π x)
  refine ⟨s.biUnion fun x ↦ (F x).image fun ψ ↦ LinearMap.tensorComponent ψ (centralizerDefect π x),
    le_antisymm ?_ (key _ fun x hx ↦ hF x _ fun ψ hψ ↦ ?_)⟩
  · rw [Ideal.span_le, centralizerHopfIdeal_toIdeal_eq_span_tensorComponent]
    intro y hy
    obtain ⟨x, -, hy⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hy)
    obtain ⟨ψ, -, rfl⟩ := Finset.mem_image.mp hy
    exact Ideal.subset_span ⟨(x, ψ), rfl⟩
  · rw [AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨x, hx, Finset.mem_image_of_mem _ hψ⟩))

/-- A point of `G` kills the centralizer ideal exactly when it commutes with the point of `L`
carried by any injective algebra map `ψ` out of `A ⊗[R] C`. The identity of `A ⊗[R] C`
carries the universal point of `L`; the left unitor `R ⊗[R] C ≃ C` is used for rational
points. -/
theorem centralizerHopfIdeal_le_ker_iff_commute_of_injective {A : Type x} {B : Type y}
    [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] (g : WithConv (H →ₐ[R] A))
    (ψ : A ⊗[R] C →ₐ[R] B) (hψ : Function.Injective ψ) :
    (centralizerHopfIdeal π).toIdeal ≤ RingHom.ker (g.ofConv : H →+* A) ↔
      Commute (AlgHom.mapValue (ψ.comp Algebra.TensorProduct.includeLeft) g)
        (BialgHom.mapDomain π (toConv (ψ.comp Algebra.TensorProduct.includeRight))) := by
  rw [centralizerHopfIdeal, HopfIdeal.ofIdealOfPointsSubgroup_toIdeal]
  exact centralizerIdeal_le_ker_iff_commute_of_injective π g ψ hψ

/-- A point of `G` killing the centralizer ideal commutes with every point of `L` over every
extension of its value algebra. -/
theorem commute_mapValue_mapDomain_of_centralizerHopfIdeal_le_ker {A : Type x} {B : Type y}
    [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] {g : WithConv (H →ₐ[R] A)}
    (hg : (centralizerHopfIdeal π).toIdeal ≤ RingHom.ker (g.ofConv : H →+* A)) (φ : A →ₐ[R] B)
    (t : WithConv (C →ₐ[R] B)) :
    Commute (AlgHom.mapValue φ g) (BialgHom.mapDomain π t) := by
  have h := ((centralizerHopfIdeal_le_ker_iff_commute_of_injective π g (AlgHom.id _ _)
    Function.injective_id).mp hg).map
    (AlgHom.mapValue (H := H) (Algebra.TensorProduct.productMap φ t.ofConv))
  have hleft : AlgHom.mapValue (H := H) (Algebra.TensorProduct.productMap φ t.ofConv)
      (AlgHom.mapValue ((AlgHom.id R _).comp Algebra.TensorProduct.includeLeft) g) =
      AlgHom.mapValue φ g := by
    apply ofConv_injective
    ext x
    simp [AlgHom.mapValue_apply]
  have hright : AlgHom.mapValue (H := H) (Algebra.TensorProduct.productMap φ t.ofConv)
      (BialgHom.mapDomain π (toConv ((AlgHom.id R _).comp Algebra.TensorProduct.includeRight))) =
      BialgHom.mapDomain π t := by
    apply ofConv_injective
    ext x
    simp [AlgHom.mapValue_apply, BialgHom.mapDomain_apply]
  rwa [hleft, hright] at h

/-- **A point of `G` kills the centralizer ideal exactly when it commutes with every point of
`L` over every extension of its value algebra.** Quantifying over extensions is what makes
the condition functorial: the universal extension `A ⊗[R] C` carries the universal point of
`L`. -/
theorem centralizerHopfIdeal_le_ker_iff {A : Type x} [CommRing A] [Algebra R A]
    (g : WithConv (H →ₐ[R] A)) :
    (centralizerHopfIdeal π).toIdeal ≤ RingHom.ker (g.ofConv : H →+* A) ↔
      ∀ ⦃B : Type (max w x)⦄ [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
        (t : WithConv (C →ₐ[R] B)),
        Commute (AlgHom.mapValue φ g) (BialgHom.mapDomain π t) := by
  constructor
  · intro hg B _ _ φ t
    exact commute_mapValue_mapDomain_of_centralizerHopfIdeal_le_ker π hg φ t
  · intro h
    have hu := h (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] C)
      (toConv (Algebra.TensorProduct.includeRight :
        C →ₐ[R] A ⊗[R] C))
    rw [centralizerHopfIdeal_le_ker_iff_commute_of_injective π g (AlgHom.id R _)
      Function.injective_id, AlgHom.id_comp, AlgHom.id_comp]
    exact hu

/-- The subgroup of `A`-valued points of `G` cut out by the centralizer ideal. -/
noncomputable abbrev centralizerPointsSubgroup (A : CommAlgCat.{x} R) :
    Subgroup (WithConv (H →ₐ[R] A)) :=
  CommHopfAlgCat.quotientPointsSubgroup (CommHopfAlgCat.of R H) (centralizerHopfIdeal π) A

/-- The points of the centralizer are the points of `G` commuting with every point of `L`
over every extension of the value algebra. -/
theorem mem_centralizerPointsSubgroup_iff (A : CommAlgCat.{x} R) (g : WithConv (H →ₐ[R] A)) :
    g ∈ centralizerPointsSubgroup π A ↔
      ∀ ⦃B : Type (max w x)⦄ [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
        (t : WithConv (C →ₐ[R] B)),
        Commute (AlgHom.mapValue φ g) (BialgHom.mapDomain π t) := by
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker, AlgHom.toRingHom_eq_coe,
    centralizerHopfIdeal_le_ker_iff]

/-! ## Functoriality -/

/-- **A smaller subgroup has a larger centralizer.** If `L' → G` factors through `L → G` along the
homomorphism `L' → L` with coordinate map `ψ`, then every point of `G` centralizing `L` centralizes
`L'`. -/
theorem centralizerHopfIdeal_comp_le {C' : Type y} [CommRing C'] [Bialgebra R C']
    [Module.Projective R C'] (ψ : C →ₐc[R] C') :
    centralizerHopfIdeal (ψ.comp π) ≤ centralizerHopfIdeal π := by
  -- Test on the quotient point of `H` by the centralizer ideal of `L`.
  let g : WithConv (H →ₐ[R] H ⧸ (centralizerHopfIdeal π).toIdeal) :=
    toConv (Ideal.Quotient.mkₐ R (centralizerHopfIdeal π).toIdeal)
  have hker : RingHom.ker (g.ofConv : H →+* H ⧸ (centralizerHopfIdeal π).toIdeal) =
      (centralizerHopfIdeal π).toIdeal :=
    Ideal.Quotient.mkₐ_ker R _
  have hg : (centralizerHopfIdeal π).toIdeal ≤
      RingHom.ker (g.ofConv : H →+* H ⧸ (centralizerHopfIdeal π).toIdeal) := hker.ge
  have hg' : (centralizerHopfIdeal (ψ.comp π)).toIdeal ≤
      RingHom.ker (g.ofConv : H →+* H ⧸ (centralizerHopfIdeal π).toIdeal) := by
    rw [centralizerHopfIdeal_le_ker_iff]
    intro B _ _ φ t
    rw [BialgHom.mapDomain_comp, MonoidHom.comp_apply]
    exact commute_mapValue_mapDomain_of_centralizerHopfIdeal_le_ker π hg φ _
  rwa [hker, HopfIdeal.toIdeal_le_toIdeal] at hg'

/-- If the coordinate map `ψ` of `L' → L` has an `R`-linear left inverse `θ`, then `L' → L → G` and
`L → G` have the same centralizer. Over a field this holds whenever `ψ` is injective. -/
theorem centralizerHopfIdeal_comp_eq_of_leftInverse {C' : Type y} [CommRing C'] [Bialgebra R C']
    [Module.Projective R C'] (ψ : C →ₐc[R] C') (θ : C' →ₗ[R] C) (hθ : Function.LeftInverse θ ψ) :
    centralizerHopfIdeal (ψ.comp π) = centralizerHopfIdeal π := by
  refine le_antisymm (centralizerHopfIdeal_comp_le π ψ) ?_
  -- Test on the quotient point `g` of `H` by the centralizer ideal of `L'`.
  let A := H ⧸ (centralizerHopfIdeal (ψ.comp π)).toIdeal
  let g : WithConv (H →ₐ[R] A) := toConv (Ideal.Quotient.mkₐ R _)
  have hker : RingHom.ker (g.ofConv : H →+* A) = (centralizerHopfIdeal (ψ.comp π)).toIdeal :=
    Ideal.Quotient.mkₐ_ker R _
  -- The universal point of `L'` over `A` is a point of `L` through an injective algebra map.
  let j : A ⊗[R] C →ₐ[R] A ⊗[R] C' := Algebra.TensorProduct.map (AlgHom.id R A) ψ.toAlgHom
  have hj : Function.Injective j := by
    refine Function.LeftInverse.injective (g := θ.lTensor A) fun z ↦ ?_
    induction z with
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | tmul a c => exact congrArg (a ⊗ₜ[R] ·) (hθ c)
  have h := (centralizerHopfIdeal_le_ker_iff_commute_of_injective (ψ.comp π) g (AlgHom.id R _)
    Function.injective_id).mp hker.ge
  have hg : (centralizerHopfIdeal π).toIdeal ≤ RingHom.ker (g.ofConv : H →+* A) := by
    rw [centralizerHopfIdeal_le_ker_iff_commute_of_injective π g j hj]
    have hl : j.comp Algebra.TensorProduct.includeLeft =
        (AlgHom.id R _).comp Algebra.TensorProduct.includeLeft := by
      ext a
      simp [j]
    have hr : mapDomain π (toConv (j.comp Algebra.TensorProduct.includeRight)) =
        mapDomain (ψ.comp π)
          (toConv ((AlgHom.id R _).comp Algebra.TensorProduct.includeRight)) := by
      apply ofConv_injective
      ext x
      simp [j, mapDomain_apply]
    rwa [hl, hr]
  rwa [hker, HopfIdeal.toIdeal_le_toIdeal] at hg

section Ambient

variable {K : Type y} [CommRing K] [HopfAlgebra R K]

/-- A homomorphism `G → G'` with coordinate map `ρ` sends the centralizer of `L → G` into the
centralizer of the composite `L → G → G'`. -/
theorem centralizerHopfIdeal_comp_le_ker (ρ : K →ₐc[R] H) {A : Type x} [CommRing A] [Algebra R A]
    {g : WithConv (H →ₐ[R] A)}
    (hg : (centralizerHopfIdeal π).toIdeal ≤ RingHom.ker (g.ofConv : H →+* A)) :
    (centralizerHopfIdeal (π.comp ρ)).toIdeal ≤
      RingHom.ker ((mapDomain ρ g).ofConv : K →+* A) := by
  rw [centralizerHopfIdeal_le_ker_iff]
  intro B _ _ φ t
  rw [← mapDomain_mapValue_apply, mapDomain_comp, MonoidHom.comp_apply]
  exact (commute_mapValue_mapDomain_of_centralizerHopfIdeal_le_ker π hg φ t).map (mapDomain ρ)

/-- A closed immersion `G → G'` detects membership in the centralizer of `L → G`, over every value
algebra. Here `ρ` is the surjective coordinate map of the immersion. So the centralizer of `L` in
`G` is the inverse image of its centralizer in `G'`. -/
theorem centralizerHopfIdeal_comp_le_ker_iff (ρ : K →ₐc[R] H) (hρ : Function.Surjective ρ)
    (π : H →ₐc[R] C) {A : Type x} [CommRing A] [Algebra R A] (g : WithConv (H →ₐ[R] A)) :
    (centralizerHopfIdeal (π.comp ρ)).toIdeal ≤
        RingHom.ker ((mapDomain ρ g).ofConv : K →+* A) ↔
      (centralizerHopfIdeal π).toIdeal ≤ RingHom.ker (g.ofConv : H →+* A) := by
  refine ⟨fun hg ↦ ?_, centralizerHopfIdeal_comp_le_ker π ρ⟩
  rw [centralizerHopfIdeal_le_ker_iff]
  intro B _ _ φ t
  have h := commute_mapValue_mapDomain_of_centralizerHopfIdeal_le_ker (π.comp ρ) hg φ t
  rw [← mapDomain_mapValue_apply, mapDomain_comp, MonoidHom.comp_apply] at h
  exact (commute_map_iff (mapDomain_injective_of_surjective ρ hρ)).mp h

end Ambient

/-! ## Central subgroups -/

/-- **The centralizer is the whole group exactly when the coordinate map `π` is a central point of
`G`**, with values in `C`. Here `L → G` need not be a closed immersion; for a closed subgroup
see `BialgHom.centralizerHopfIdeal_eq_bot_iff_isCentral`. -/
theorem centralizerHopfIdeal_eq_bot_iff_isCentralPoint :
    centralizerHopfIdeal π = ⊥ ↔ HopfAlgebra.IsCentralPoint (toConv π.toAlgHom) := by
  -- Test both sides on the universal point of `G`.
  have hbot : centralizerHopfIdeal π = ⊥ ↔ (centralizerHopfIdeal π).toIdeal ≤
      RingHom.ker ((toConv (AlgHom.id R H)).ofConv : H →+* H) := by
    rw [← HopfIdeal.toIdeal_le_toIdeal.trans le_bot_iff, HopfIdeal.bot_toIdeal,
      ofConv_toConv, AlgHom.id_toRingHom,
      (RingHom.injective_iff_ker_eq_bot _).mp Function.injective_id]
  rw [hbot, centralizerHopfIdeal_le_ker_iff_commute_of_injective π (toConv (AlgHom.id R H))
    (Algebra.TensorProduct.comm R H (C)).toAlgHom
    (Algebra.TensorProduct.comm R H (C)).injective,
    HopfAlgebra.isCentralPoint_iff_commute_includeRight, Commute.symm_iff]
  have hleft : AlgHom.mapValue (H := H)
      ((Algebra.TensorProduct.comm R H (C)).toAlgHom.comp
        Algebra.TensorProduct.includeLeft) (toConv (AlgHom.id R H)) =
      toConv Algebra.TensorProduct.includeRight := by
    apply ofConv_injective
    ext x
    simp [AlgHom.mapValue_apply]
  have hright : BialgHom.mapDomain π (toConv
      ((Algebra.TensorProduct.comm R H (C)).toAlgHom.comp
        Algebra.TensorProduct.includeRight)) =
      AlgHom.mapValue Algebra.TensorProduct.includeLeft (toConv π.toAlgHom) := by
    apply ofConv_injective
    ext x
    simp [AlgHom.mapValue_apply, BialgHom.mapDomain_apply]
  rw [hleft, hright]

/-- **The centralizer of a closed subgroup is the whole group exactly when the subgroup is
central.** -/
theorem centralizerHopfIdeal_eq_bot_iff_isCentral {C : Type w} [CommRing C] [HopfAlgebra R C]
    [Module.Projective R C] (π : H →ₐc[R] C) (hπ : Function.Surjective π) :
    centralizerHopfIdeal π = ⊥ ↔ (HopfIdeal.kerOfSurjective π hπ).IsCentral := by
  rw [centralizerHopfIdeal_eq_bot_iff_isCentralPoint]
  constructor
  · intro h
    rw [CommHopfAlgCat.isCentral_iff_forall_isCentralPoint (CommHopfAlgCat.of R H)]
    intro A g hg
    obtain ⟨t, rfl⟩ : g ∈ (BialgHom.mapDomain (A := A) π).range :=
      HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range π hπ A ▸ hg
    rw [BialgHom.mapDomain_apply, ← ofConv_toConv π.toAlgHom, ← AlgHom.mapValue_apply]
    exact h.mapValue t.ofConv
  · intro hI
    refine CommHopfAlgCat.isCentralPoint_of_mem_quotientPointsSubgroup (CommHopfAlgCat.of R H) _ hI
      (CommAlgCat.of R C) ?_
    exact (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mpr fun x hx ↦
      (HopfIdeal.mem_kerOfSurjective ..).mp hx

/-! ## Rational points -/

/-- **A rational point lies in the centralizer exactly when conjugation by it fixes the
coordinate map of the homomorphism `L → G`.** -/
theorem centralizerHopfIdeal_le_ker_iff_comp_pointConjugationAlgHom_eq
    (g : WithConv (H →ₐ[R] R)) :
    (centralizerHopfIdeal π).toIdeal ≤ RingHom.ker (g.ofConv : H →+* R) ↔
      π.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom g) = π.toAlgHom := by
  rw [centralizerHopfIdeal_le_ker_iff_commute_of_injective π g
    (Algebra.TensorProduct.lid R C).toAlgHom
    (Algebra.TensorProduct.lid R C).injective]
  have hleft : AlgHom.mapValue (H := H)
      ((Algebra.TensorProduct.lid R C).toAlgHom.comp
        Algebra.TensorProduct.includeLeft) g =
      AlgHom.mapValue (Algebra.ofId R C) g := by
    apply ofConv_injective
    ext x
    simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.lid_tmul,
      Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]
  have hright : BialgHom.mapDomain π (toConv
      ((Algebra.TensorProduct.lid R C).toAlgHom.comp
        Algebra.TensorProduct.includeRight)) = toConv π.toAlgHom := by
    apply ofConv_injective
    ext x
    simp [BialgHom.mapDomain_apply]
  have hconj := HopfAlgebra.comp_pointConjugationAlgHom g (toConv π.toAlgHom)
  rw [ofConv_toConv] at hconj
  rw [hleft, hright, ← toConv_injective.eq_iff, hconj, commute_iff_eq, ← mul_inv_eq_iff_eq_mul]

section Commutative

variable {C : Type w} [CommRing C] [HopfAlgebra R C] [Coalgebra.IsCocomm R C]
  [Module.Projective R C] (π : H →ₐc[R] C) (hπ : Function.Surjective π)

/-- **A commutative closed subgroup lies in its own centralizer.** Commutativity of `L` is
cocommutativity of its coordinate algebra. -/
theorem centralizerHopfIdeal_le_kerOfSurjective :
    centralizerHopfIdeal π ≤ HopfIdeal.kerOfSurjective π hπ := by
  intro x hx
  have hle : (centralizerHopfIdeal π).toIdeal ≤
      RingHom.ker ((toConv π.toAlgHom).ofConv : H →+* C) := by
    rw [centralizerHopfIdeal_le_ker_iff]
    intro B _ _ φ t
    have hφ : AlgHom.mapValue φ (toConv π.toAlgHom) = BialgHom.mapDomain π (toConv φ) := by
      rw [AlgHom.mapValue_apply, BialgHom.mapDomain_apply, ofConv_toConv, ofConv_toConv]
    rw [hφ]
    exact (Commute.all (toConv φ) t).map (BialgHom.mapDomain π)
  rw [HopfIdeal.mem_kerOfSurjective]
  exact RingHom.mem_ker.mp (hle (HopfIdeal.mem_toIdeal.mpr hx))

/-- **A commutative closed subgroup `L` lies in the centralizer of each composite `L' → L → G`.** -/
theorem centralizerHopfIdeal_comp_le_kerOfSurjective {C' : Type y} [CommRing C'] [Bialgebra R C']
    [Module.Projective R C'] (ψ : C →ₐc[R] C') :
    centralizerHopfIdeal (ψ.comp π) ≤ HopfIdeal.kerOfSurjective π hπ :=
  (centralizerHopfIdeal_comp_le π ψ).trans (centralizerHopfIdeal_le_kerOfSurjective π hπ)

end Commutative

end BialgHom

namespace TauCeti.HopfIdeal

open BialgHom

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]

/-- For a closed subgroup `L` of `G` with ideal `J`, the rational points of the centralizer of `L`
are the rational points that centralize `L`. -/
theorem mem_centralizerPoints_iff_centralizerHopfIdeal_le_ker {J : HopfIdeal R H}
    [Module.Projective R (H ⧸ J.toIdeal)] {g : WithConv (H →ₐ[R] R)} :
    g ∈ J.centralizerPoints ↔
      (centralizerHopfIdeal
          (Bialgebra.Quotient.mkBialgHom J.toIdeal : H →ₐc[R] H ⧸ J.toIdeal)).toIdeal ≤
        RingHom.ker (g.ofConv : H →+* R) := by
  rw [centralizerHopfIdeal_le_ker_iff_comp_pointConjugationAlgHom_eq, mem_centralizerPoints_iff,
    AlgHom.ext_iff]
  exact forall_congr' fun x ↦ (Ideal.Quotient.eq (I := J.toIdeal)).symm

end TauCeti.HopfIdeal
