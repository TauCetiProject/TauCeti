/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Translation
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Separation
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.ClosedPoints
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Solvability
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero

/-!
# Fixed points of a maximal torus on an orbit in projective space

Let `G` be an affine group of finite type over an algebraically closed field of characteristic
zero, `T` a maximal torus, given as a closed diagonalizable subgroup, and `O` the orbit of a line
`[m]` in the projective space of a representation of `G`. The normalizer of `T` acts transitively on
the fixed points of `T` in `O`, because the maximal tori of the stabilizer of `[m]` are conjugate.
If `T` is its own centralizer, then the points of the centralizer fix every fixed point of `T`, so
the action factors through the Weyl group. Hence `T` has at most as many fixed points in `O` as the
Weyl group has elements.

For the flag variety `G/B` of a reductive group the number of fixed points is the order of the Weyl
group; only the upper bound is proved here.

## Main results

* `TauCeti.HopfIdeal.IsMaximalTorus.encard_fixed_range_projectiveOrbitMap_le`: the number of fixed
  points of `T` in an orbit is at most the order of the Weyl group.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 17.
* J. S. Milne, *Algebraic Groups* (online notes, v2.00), Lemma 21.41.
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace WithConv

namespace TauCeti.HopfIdeal

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {H : FiniteTypeCommHopfAlgCat.{u, u} k} {X : Type u} [CommGroup X]
  {π : H →ₐc[k] MonoidAlgebra k X} {hπ : Function.Surjective π}
  {M : Type u} [AddCommGroup M] [Module k M] [Comodule k H M] [Module.Finite k M]

omit [IsAlgClosed k] [CharZero k] in
/-- Two rational points give the same point of the orbit of `[m]` exactly when they lie in the
same coset of the stabilizer of the line. -/
private theorem projectiveOrbitMap_kernelPoint_eq_iff_inv_mul_mem (m : M)
    (hm : Module.IsUnimodular k m) (g h : WithConv (H →ₐ[k] k)) :
    Comodule.projectiveOrbitMap (H := H) m hm (AlgHom.kernelPoint g.ofConv) =
        Comodule.projectiveOrbitMap (H := H) m hm (AlgHom.kernelPoint h.ofConv) ↔
      g⁻¹ * h ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj
        ((k ∙ m).stabilizerHopfIdeal H) (CommAlgCat.of k k) := by
  exact (Comodule.projectiveOrbitMap_kernelPoint_eq_iff g h m hm).trans
    (Comodule.mem_quotientPointsSubgroup_stabilizerHopfIdeal_span_iff m hm (g⁻¹ * h)).symm

/-- If the diagonalizable subgroup `T` cut out by `π` fixes the point `g • [m]` of the orbit of
`[m]`, then the conjugate by `g` of the stabilizer of the line `k ∙ m` contains `T`. -/
private theorem conjugate_stabilizerHopfIdeal_le_of_fixed (m : M) (hm : Module.IsUnimodular k m)
    (g : WithConv (H →ₐ[k] k))
    (hg : ∀ t : WithConv (MonoidAlgebra k X →ₐ[k] k),
      (Comodule.projectivePointTranslation (M := M) (BialgHom.mapDomain π t)).hom
          (Comodule.projectiveOrbitMap (H := H) m hm (AlgHom.kernelPoint g.ofConv)) =
        Comodule.projectiveOrbitMap (H := H) m hm (AlgHom.kernelPoint g.ofConv)) :
    ((k ∙ m).stabilizerHopfIdeal H).conjugate g ≤ kerOfSurjective π hπ := by
  have := isReduced_of_smoothCommHopfAlgProperty (smoothCommHopfAlgProperty_of_charZero k
    (FiniteTypeCommHopfAlgCat.quotient H (kerOfSurjective π hπ)).obj)
  refine le_of_quotientPointsSubgroup_le (K := k) fun p hp ↦ ?_
  rw [quotientPointsSubgroup_kerOfSurjective_eq_range] at hp
  obtain ⟨t, rfl⟩ := hp
  rw [← CommHopfAlgCat.extendPoint_inv_mul_mul_mem_quotientPointsSubgroup_iff_mem_conjugate,
    HopfAlgebra.extendPoint_self]
  have h := hg t
  rw [Comodule.projectivePointTranslation_projectiveOrbitMap_kernelPoint, eq_comm,
    projectiveOrbitMap_kernelPoint_eq_iff_inv_mul_mem, ← mul_assoc] at h
  exact h

omit [IsAlgClosed k] [CharZero k] in
/-- If `T` is its own centralizer and fixes the point `g • [m]`, then two points of the normalizer
of `T` that differ by a point of the centralizer translate `g • [m]` to the same point. -/
private theorem projectiveOrbitMap_kernelPoint_mul_eq_of_mem_centralizer
    (hcentralizer : kerOfSurjective π hπ ≤ BialgHom.centralizerHopfIdeal π)
    (m : M) (hm : Module.IsUnimodular k m) (g : WithConv (H →ₐ[k] k))
    (hg : ∀ t : WithConv (MonoidAlgebra k X →ₐ[k] k),
      (Comodule.projectivePointTranslation (M := M) (BialgHom.mapDomain π t)).hom
          (Comodule.projectiveOrbitMap (H := H) m hm (AlgHom.kernelPoint g.ofConv)) =
        Comodule.projectiveOrbitMap (H := H) m hm (AlgHom.kernelPoint g.ofConv))
    {p n : BialgHom.normalizerPoints π hπ}
    (h : p⁻¹ * n ∈ (BialgHom.centralizerPointsSubgroup π
      (CommAlgCat.of k k)).subgroupOf (BialgHom.normalizerPoints π hπ)) :
    Comodule.projectiveOrbitMap (H := H) m hm (AlgHom.kernelPoint
        (n * g : WithConv (H →ₐ[k] k)).ofConv) =
      Comodule.projectiveOrbitMap (H := H) m hm (AlgHom.kernelPoint
        (p * g : WithConv (H →ₐ[k] k)).ofConv) := by
  rw [← BialgHom.ker_normalizerCharacterHom, MonoidHom.mem_ker,
    BialgHom.normalizerCharacterHom_eq_one_iff_centralizerHopfIdeal_le_ker] at h
  have hmem : (p : WithConv (H →ₐ[k] k))⁻¹ * n ∈
      CommHopfAlgCat.quotientPointsSubgroup H.obj (kerOfSurjective π hπ) (CommAlgCat.of k k) :=
    (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mpr fun x hx ↦ h (hcentralizer hx)
  rw [quotientPointsSubgroup_kerOfSurjective_eq_range] at hmem
  obtain ⟨t, ht⟩ := hmem
  have h := hg t
  rw [Comodule.projectivePointTranslation_projectiveOrbitMap_kernelPoint, ht] at h
  have h' := congrArg (Comodule.projectivePointTranslation (M := M)
    (p : WithConv (H →ₐ[k] k))).hom h
  rwa [Comodule.projectivePointTranslation_projectiveOrbitMap_kernelPoint,
    Comodule.projectivePointTranslation_projectiveOrbitMap_kernelPoint, ← mul_assoc,
    mul_inv_cancel_left] at h'

/-- **A maximal torus that is its own centralizer has at most as many fixed points on an orbit as
its Weyl group has elements.** Here `T` is the closed diagonalizable subgroup cut out by `π`, the
orbit is that of the line `[m]` in projective space, and a fixed point is a closed point that the
translations by all rational points of `T` fix. -/
theorem IsMaximalTorus.encard_fixed_range_projectiveOrbitMap_le
    (hT : IsMaximalTorus k H.obj (kerOfSurjective π hπ))
    (hcentralizer : kerOfSurjective π hπ ≤ BialgHom.centralizerHopfIdeal π)
    (m : M) (hm : Module.IsUnimodular k m) :
    {x ∈ Set.range (Comodule.projectiveOrbitMap (H := H) m hm) | x ∈ closedPoints _ ∧
      ∀ t : WithConv (MonoidAlgebra k X →ₐ[k] k),
        (Comodule.projectivePointTranslation (M := M) (BialgHom.mapDomain π t)).hom x =
          x}.encard ≤ ENat.card (BialgHom.weylGroup π hπ) := by
  let o (g : WithConv (H →ₐ[k] k)) :=
    Comodule.projectiveOrbitMap (H := H) m hm (AlgHom.kernelPoint g.ofConv)
  have hclosed {x} (hx : x ∈ Set.range (Comodule.projectiveOrbitMap (H := H) m hm))
      (hxc : x ∈ closedPoints _) : ∃ g, o g = x :=
    (Comodule.range_projectiveOrbitMap_kernelPoint_eq_range_inter_closedPoints m hm).ge ⟨hx, hxc⟩
  rcases Set.eq_empty_or_nonempty {x ∈ Set.range (Comodule.projectiveOrbitMap (H := H) m hm) |
    x ∈ closedPoints _ ∧ ∀ t : WithConv (MonoidAlgebra k X →ₐ[k] k),
      (Comodule.projectivePointTranslation (M := M) (BialgHom.mapDomain π t)).hom x = x} with
    hempty | ⟨x₀, hx₀, hxc₀, hfix₀⟩
  · rw [hempty, Set.encard_empty]
    exact zero_le
  obtain ⟨g₀, rfl⟩ := hclosed hx₀ hxc₀
  -- Every fixed point is the translate of `g₀ • [m]` by the chosen representative of an element
  -- of the Weyl group.
  let N := BialgHom.normalizerQuotientCentralizerEquiv π hπ
  have hN (w : BialgHom.weylGroup π hπ) :
      ∃ n : BialgHom.normalizerPoints π hπ, N (QuotientGroup.mk n) = w := by
    obtain ⟨n, hn⟩ := QuotientGroup.mk_surjective (N.symm w)
    exact ⟨n, by rw [hn, N.apply_symm_apply]⟩
  choose n hn using hN
  refine (Set.encard_le_encard (t := Set.range fun w ↦ o (n w * g₀)) ?_).trans ?_
  · rintro x ⟨hx, hxc, hfix⟩
    obtain ⟨g, rfl⟩ := hclosed hx hxc
    obtain ⟨p, hp, hpg⟩ := hT.exists_mem_stabilizer_smul_mk_eq
      (conjugate_stabilizerHopfIdeal_le_of_fixed m hm g₀ hfix₀)
      (conjugate_stabilizerHopfIdeal_le_of_fixed m hm g hfix)
    have hpo : o (p * g₀) = o g :=
      (projectiveOrbitMap_kernelPoint_eq_iff_inv_mul_mem m hm _ _).mpr (QuotientGroup.eq.mp hpg)
    let p' : BialgHom.normalizerPoints π hπ := ⟨p, by
      rwa [BialgHom.mem_normalizerPoints, ← smul_eq_conjugate, ← MulAction.mem_stabilizer_iff]⟩
    refine ⟨N (QuotientGroup.mk p'), ?_⟩
    -- The representative of this element differs from `p` by a point of the centralizer.
    exact (projectiveOrbitMap_kernelPoint_mul_eq_of_mem_centralizer hcentralizer m hm g₀ hfix₀
      (QuotientGroup.eq.mp (N.injective (hn _)).symm)).trans hpo
  · rw [← Set.image_univ]
    exact (Set.encard_image_le _ _).trans_eq (Set.encard_univ _)

end TauCeti.HopfIdeal
