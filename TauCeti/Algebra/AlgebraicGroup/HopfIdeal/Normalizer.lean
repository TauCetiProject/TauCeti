/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.Coaction
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Basic
public import TauCeti.Algebra.AlgebraicGroup.PointsFunctor
public import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Kernel
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Naturality
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.TensorProduct.Ideal

/-!
# The normalizer of a closed subgroup

Let `G = Spec H` be an affine group over a field `k` and `K ⊆ G` a closed subgroup, cut out by
a Hopf ideal `J`. Its *normalizer* `N_G(K)` is the closed subgroup whose `A`-points, for every
commutative `k`-algebra `A`, are the points `g ∈ G(A)` that normalize `K` after every extension
of scalars: for every `A`-algebra `C` and every `h ∈ G(C)`, `h ∈ K(C)` exactly when
`g h g⁻¹ ∈ K(C)`. This is Milne's definition of the normalizer as a subgroup functor; testing
after every extension of the value algebra, rather than on `A`-points alone, is what makes it
the scheme-theoretic normalizer, including its infinitesimal structure.

The normalizer is constructed as the stabilizer of the subspace `J ⊆ O(G)` under the conjugation
action of `G` on its own coordinate ring, `(g · f)(x) = f(g⁻¹ x g)`. It is the basic tool for
comparing a closed subgroup with the subgroups that normalize it, such as the parabolic
normalizer of a horospherical subgroup.

## Main declarations

* `TauCeti.HopfIdeal.normalizer`: the Hopf ideal of the normalizer of a closed subgroup.
* `TauCeti.HopfIdeal.mem_quotientPointsSubgroup_normalizer_iff`: its points are the points
  normalizing the subgroup after every extension of the value algebra.
* `TauCeti.HopfIdeal.eq_normalizer_of_forall_mem_iff`: the normalizer is the only Hopf ideal
  with these points.
* `TauCeti.HopfIdeal.normalizer_le`: a closed subgroup lies in its normalizer.
* `TauCeti.HopfIdeal.isNormal_map_normalizer`: a closed subgroup is normal in its normalizer.
* `TauCeti.HopfIdeal.isNormal_map_of_normalizer_le`: a subgroup of the normalizer intersects
  the normalized subgroup in a normal subgroup.
* `TauCeti.HopfIdeal.normalizer_le_of_isNormal_map`: the normalizer contains every closed
  subgroup in which the given subgroup is normal.
* `TauCeti.HopfIdeal.mem_quotientPointsSubgroup_normalizer_iff_conjugate_eq`: the rational points
  of the normalizer are the rational points whose conjugation fixes the subgroup.
* `TauCeti.HopfIdeal.normalizer_eq_bot_iff`: the normalizer is the whole group exactly when the
  subgroup is normal.
* `TauCeti.HopfIdeal.normalizer_bot` and `TauCeti.HopfIdeal.normalizer_augmentation`: the
  whole group and the trivial subgroup are normalized by the whole group.
* `TauCeti.HopfIdeal.normalizer_conjugate`: the normalizer is equivariant under conjugation by
  rational points, `N_G(gKg⁻¹) = g N_G(K) g⁻¹`.
* `TauCeti.HopfIdeal.normalizer_map_le`: the inverse image of a normalizer under a homomorphism
  normalizes the inverse image of the subgroup.
* `TauCeti.HopfIdeal.normalizer_map_of_surjective`: for closed subgroups `K ⊆ G' ⊆ G`, the
  normalizer of `K` in `G'` is `G' ∩ N_G(K)`. In particular the normalizer does not depend on
  how `G` is embedded as a closed subgroup of a larger group.

## Implementation notes

The point description of the stabilizer compares the conjugated scalar extension `A ⊗ J` with
the points of `K`, by testing against the universal point of `K` over `A`, with values in
`A ⊗ (H ⧸ J)`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §1.j, pp. 31–33.
-/

public section

open CategoryTheory TensorProduct WithConv

namespace TauCeti

namespace HopfIdeal

universe u v w

noncomputable section

section Construction

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]

/-- The conjugation action `(g · f)(x) = f(g⁻¹ x g)` of the affine group `Spec H` on its own
coordinate ring, as a comodule structure. It is not an instance: `H` already carries the regular
comodule structure of right translation. -/
@[implicit_reducible]
private def conjugationComodule : Comodule k H H :=
  (HopfAlgebra.conjugationComoduleAlgebra (R := k) (H := H)).toComodule

attribute [local instance high] conjugationComodule

private theorem conjugationComodule_coact (f : H) :
    Comodule.coact (R := k) (C := H) f = HopfAlgebra.conjugationCoactAlgHom k H f :=
  HopfAlgebra.conjugationComoduleAlgebra_coact_apply f

/-- The Hopf ideal of the **normalizer** `N_G(K)` of the closed subgroup `K` cut out by `J`.

It is the stabilizer of the subspace `J` of the coordinate ring under the conjugation action
`(g · f)(x) = f(g⁻¹ x g)`. Its points are characterized by
`TauCeti.HopfIdeal.mem_quotientPointsSubgroup_normalizer_iff`. -/
def normalizer (J : HopfIdeal k H) : HopfIdeal k H :=
  (J.toIdeal.restrictScalars k).stabilizerHopfIdeal H

/-- The normalizer is the stabilizer of `J` under the conjugation comodule structure
`HopfAlgebra.conjugationComoduleAlgebra`. -/
theorem normalizer_def (J : HopfIdeal k H) :
    letI := (HopfAlgebra.conjugationComoduleAlgebra (R := k) (H := H)).toComodule
    J.normalizer = (J.toIdeal.restrictScalars k).stabilizerHopfIdeal H :=
  (rfl)

/-- Evaluating the conjugation action of `g ∈ G(A)` on `1 ⊗ f` at a point `x ∈ G(C)`, over an
algebra map `φ : A → C`, evaluates `f` at the conjugate `φ(g)⁻¹ x φ(g)`. -/
private theorem productMap_endOfPoint_one_tmul {A C : Type*} [CommRing A] [Algebra k A]
    [CommRing C] [Algebra k C] (g : WithConv (H →ₐ[k] A)) (φ : A →ₐ[k] C)
    (x : WithConv (H →ₐ[k] C)) (f : H) :
    Algebra.TensorProduct.productMap φ x.ofConv (Comodule.endOfPoint H g.ofConv (1 ⊗ₜ[k] f)) =
      ((toConv (φ.comp g.ofConv))⁻¹ * x * toConv (φ.comp g.ofConv)).ofConv f := by
  have hcomm (t : H ⊗[k] H) :
      Algebra.TensorProduct.productMap φ x.ofConv
          (TensorProduct.comm k H A (LinearMap.lTensor H g.ofConv.toLinearMap t)) =
        Algebra.TensorProduct.productMap x.ofConv (φ.comp g.ofConv) t := by
    induction t with
    | tmul a b => simp [mul_comm]
    | add s t hs ht => simp only [map_add, hs, ht]
  have hconj := AlgHom.congr_fun
    (HopfAlgebra.productMap_comp_conjugationCoactAlgHom x (toConv (φ.comp g.ofConv))) f
  rw [ofConv_toConv, AlgHom.comp_apply] at hconj
  rw [Comodule.endOfPoint_tmul, one_smul, hcomm, ← hconj, ofConv_toConv,
    conjugationComodule_coact]

end Construction

section Points

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{v} k}

attribute [local instance high] conjugationComodule

/-- The points `g ∈ G(A)` such that for every algebra map `φ : A → C`, conjugation by `φ(g)⁻¹`
carries the `C`-points of the subgroup cut out by `J` into themselves. -/
private def ConjugatesInto (J : HopfIdeal k H) (A : CommAlgCat.{max v w} k)
    (g : HopfAlgebra.points (H := H) A) : Prop :=
  ∀ (C : CommAlgCat.{max v w} k) (φ : A ⟶ C) (x : HopfAlgebra.points (H := H) C),
    x ∈ CommHopfAlgCat.quotientPointsSubgroup H J C →
      (HopfAlgebra.mapPoints φ g)⁻¹ * x * HopfAlgebra.mapPoints φ g ∈
        CommHopfAlgCat.quotientPointsSubgroup H J C

/-- The conjugation action of `g` preserves the scalar extension `A ⊗ J` exactly when, after
every extension of scalars, conjugation by `g⁻¹` carries the points of the subgroup into
themselves. -/
private theorem mapsTo_endOfPoint_iff_conjugatesInto (J : HopfIdeal k H)
    (A : CommAlgCat.{max v w} k) (g : HopfAlgebra.points (H := H) A) :
    Set.MapsTo (Comodule.endOfPoint H g.ofConv) ((J.toIdeal.restrictScalars k).baseChange A)
        ((J.toIdeal.restrictScalars k).baseChange A) ↔
      ConjugatesInto.{u, v, w} J A g := by
  -- The scalar extension `A ⊗ J` is the ideal of `A ⊗ H` generated by `J`.
  have hmem (z : A ⊗[k] H) :
      z ∈ (J.toIdeal.restrictScalars k).baseChange A ↔
        z ∈ Ideal.rightTensorIdeal k A J.toIdeal := by
    rw [← Submodule.restrictScalars_mem k, ← Ideal.restrictScalars_rightTensorIdeal_eq_baseChange,
      Submodule.restrictScalars_mem]
  constructor
  · intro hmaps C φ x hx
    rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at hx ⊢
    intro j hj
    have hz := (hmem _).mp (hmaps (Submodule.tmul_mem_baseChange_of_mem (1 : A)
      ((Submodule.restrictScalars_mem k _ _).mpr (mem_toIdeal.mpr hj))))
    have hle : Ideal.rightTensorIdeal k A J.toIdeal ≤
        RingHom.ker (Algebra.TensorProduct.productMap φ.hom x.ofConv : A ⊗[k] H →+* C) := by
      rw [Ideal.rightTensorIdeal_le_iff]
      intro y hy
      simp [hx y hy]
    rw [HopfAlgebra.mapPoints_apply, ← productMap_endOfPoint_one_tmul]
    exact hle hz
  · intro h
    rw [Submodule.mapsTo_endOfPoint_baseChange_iff]
    intro ψ j hj
    apply Submodule.apply_matrixCoefficient_comp_mkQ_eq_zero_of_endOfPoint_mem_baseChange
    rw [hmem, ← Ideal.ker_tensorProduct_map_id_quotient, RingHom.mem_ker]
    -- Test against the universal point of the subgroup over `A`, with values in `A ⊗ (H ⧸ J)`.
    let C := CommAlgCat.of k (A ⊗[k] (H ⧸ J.toIdeal))
    let φ : A ⟶ C := CommAlgCat.ofHom Algebra.TensorProduct.includeLeft
    let x : HopfAlgebra.points (H := H) C :=
      toConv (Algebra.TensorProduct.includeRight.comp (Ideal.Quotient.mkₐ k J.toIdeal))
    have hx : x ∈ CommHopfAlgCat.quotientPointsSubgroup H J C := by
      rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
      intro y hy
      simp [x, Ideal.Quotient.eq_zero_iff_mem.mpr (mem_toIdeal.mpr hy)]
    have hconj := (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp (h C φ x hx) j hj
    have hproduct : Algebra.TensorProduct.productMap φ.hom x.ofConv =
        Algebra.TensorProduct.map (AlgHom.id k A) (Ideal.Quotient.mkₐ k J.toIdeal) := by
      refine Algebra.TensorProduct.ext ?_ ?_
      · rw [Algebra.TensorProduct.productMap_left, Algebra.TensorProduct.map_comp_includeLeft,
          AlgHom.comp_id, CommAlgCat.hom_ofHom]
      · exact ((Algebra.TensorProduct.productMap_right _ _).trans (ofConv_toConv _)).trans
          (Algebra.TensorProduct.map_comp_includeRight _ _).symm
    rw [HopfAlgebra.mapPoints_apply, ← productMap_endOfPoint_one_tmul, hproduct] at hconj
    exact hconj

/-- The normalizer, as a vanishing condition: `g` kills the normalizer ideal exactly when
conjugation by `g` and by `g⁻¹` preserve the points of the subgroup after every extension of
scalars. -/
private theorem normalizer_le_ker_iff (J : HopfIdeal k H) (A : CommAlgCat.{max v w} k)
    (g : HopfAlgebra.points (H := H) A) :
    J.normalizer.toIdeal ≤ RingHom.ker (g.ofConv : H →+* A) ↔
      ConjugatesInto.{u, v, w} J A g ∧ ConjugatesInto.{u, v, w} J A g⁻¹ := by
  rw [normalizer_def, Submodule.stabilizerHopfIdeal_le_ker_iff,
    Comodule.map_endOfPoint_eq_iff_mapsTo, mapsTo_endOfPoint_iff_conjugatesInto,
    mapsTo_endOfPoint_iff_conjugatesInto]

/-- **The points of the normalizer.** A point `g ∈ G(A)` lies in the normalizer of the closed
subgroup `K` cut out by `J` exactly when it normalizes `K` after every extension of the value
algebra: for every algebra map `φ : A → C` and every `h ∈ G(C)`, `h ∈ K(C)` if and only if
`φ(g) h φ(g)⁻¹ ∈ K(C)`. -/
theorem mem_quotientPointsSubgroup_normalizer_iff (J : HopfIdeal k H)
    (A : CommAlgCat.{max v w} k) (g : HopfAlgebra.points (H := H) A) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup H J.normalizer A ↔
      ∀ (C : CommAlgCat.{max v w} k) (φ : A ⟶ C) (h : HopfAlgebra.points (H := H) C),
        h ∈ CommHopfAlgCat.quotientPointsSubgroup H J C ↔
          HopfAlgebra.mapPoints φ g * h * (HopfAlgebra.mapPoints φ g)⁻¹ ∈
            CommHopfAlgCat.quotientPointsSubgroup H J C := by
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker]
  refine (normalizer_le_ker_iff J A g).trans ⟨fun ⟨hg, hginv⟩ C φ h ↦ ⟨fun hh ↦ ?_, fun hh ↦ ?_⟩,
    fun hN ↦ ⟨fun C φ x hx ↦ (hN C φ _).mpr ?_, fun C φ x hx ↦ ?_⟩⟩
  · simpa only [map_inv, inv_inv] using hginv C φ h hh
  · simpa only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using hg C φ _ hh
  · simpa only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] using hx
  · simpa only [map_inv, inv_inv] using (hN C φ x).mp hx

/-- **Uniqueness of the normalizer.** A Hopf ideal whose points are exactly the points
normalizing the closed subgroup `K` cut out by `J` after every extension of the value algebra is
the normalizer of `K`. -/
theorem eq_normalizer_of_forall_mem_iff {J N : HopfIdeal k H}
    (hN : ∀ (A : CommAlgCat.{v} k) (g : HopfAlgebra.points (H := H) A),
      g ∈ CommHopfAlgCat.quotientPointsSubgroup H N A ↔
        ∀ (C : CommAlgCat.{v} k) (φ : A ⟶ C) (h : HopfAlgebra.points (H := H) C),
          h ∈ CommHopfAlgCat.quotientPointsSubgroup H J C ↔
            HopfAlgebra.mapPoints φ g * h * (HopfAlgebra.mapPoints φ g)⁻¹ ∈
              CommHopfAlgCat.quotientPointsSubgroup H J C) :
    N = J.normalizer :=
  eq_of_forall_quotientPointsSubgroup_eq fun A ↦ Subgroup.ext fun g ↦
    (hN A g).trans (mem_quotientPointsSubgroup_normalizer_iff.{u, v, v} J A g).symm

/-- A point `g ∈ G(A)` lies in the normalizer of the closed subgroup `K` cut out by `J` as soon
as, for every algebra map `φ : A → C`, conjugation by `φ(g)` and by `φ(g)⁻¹` carry `K(C)` into
itself. -/
theorem mem_quotientPointsSubgroup_normalizer_of_conj_mem (J : HopfIdeal k H)
    (A : CommAlgCat.{max v w} k) (g : HopfAlgebra.points (H := H) A)
    (hg : ∀ (C : CommAlgCat.{max v w} k) (φ : A ⟶ C) (h : HopfAlgebra.points (H := H) C),
      h ∈ CommHopfAlgCat.quotientPointsSubgroup H J C →
        HopfAlgebra.mapPoints φ g * h * (HopfAlgebra.mapPoints φ g)⁻¹ ∈
          CommHopfAlgCat.quotientPointsSubgroup H J C)
    (hginv : ∀ (C : CommAlgCat.{max v w} k) (φ : A ⟶ C) (h : HopfAlgebra.points (H := H) C),
      h ∈ CommHopfAlgCat.quotientPointsSubgroup H J C →
        (HopfAlgebra.mapPoints φ g)⁻¹ * h * HopfAlgebra.mapPoints φ g ∈
          CommHopfAlgCat.quotientPointsSubgroup H J C) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup H J.normalizer A := by
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker]
  refine (normalizer_le_ker_iff J A g).mpr ⟨hginv, fun C φ h hh ↦ ?_⟩
  simpa only [map_inv, inv_inv] using hg C φ h hh

/-- A closed subgroup lies in its normalizer: on defining ideals, `N_G(K) ⊇ K` reads
`J.normalizer ≤ J`. -/
theorem normalizer_le (J : HopfIdeal k H) : J.normalizer ≤ J := by
  rw [le_iff_forall_quotientPointsSubgroup_le]
  intro A g hg
  have hφg (C : CommAlgCat.{v} k) (φ : A ⟶ C) :
      HopfAlgebra.mapPoints φ g ∈ CommHopfAlgCat.quotientPointsSubgroup H J C :=
    CommHopfAlgCat.mapPoints_mem_quotientPointsSubgroup H J φ hg
  exact mem_quotientPointsSubgroup_normalizer_of_conj_mem.{u, v, v} J A g
    (fun C φ _ hh ↦ mul_mem (mul_mem (hφg C φ) hh) (inv_mem (hφg C φ)))
    (fun C φ _ hh ↦ mul_mem (mul_mem (inv_mem (hφg C φ)) hh) (hφg C φ))

/-- **A closed subgroup is normal in its normalizer.** The image of `J` in the coordinate ring
`H ⧸ J.normalizer` of `N_G(K)` is a normal Hopf ideal. -/
theorem isNormal_map_normalizer (J : HopfIdeal k H) :
    (J.map (CommHopfAlgCat.mkQuotient H J.normalizer).hom).IsNormal := by
  rw [CommHopfAlgCat.isNormal_iff_quotientPointsSubgroup_normal]
  intro A
  refine ⟨fun n hn g ↦ ?_⟩
  let ι := CommHopfAlgCat.quotientPointsHom H J.normalizer A
  have hmem (m : HopfAlgebra.points (H := CommHopfAlgCat.quotient H J.normalizer) A) :
      m ∈ CommHopfAlgCat.quotientPointsSubgroup _
          (J.map (CommHopfAlgCat.mkQuotient H J.normalizer).hom) A ↔
        ι m ∈ CommHopfAlgCat.quotientPointsSubgroup H J A :=
    (CommHopfAlgCat.mkQuotient H J.normalizer).mem_quotientPointsSubgroup_map_iff_of_eq_mkQuotient
      rfl J A m
  have hg := (mem_quotientPointsSubgroup_normalizer_iff.{u, v, v} J A (ι g)).mp
    (CommHopfAlgCat.quotientPointsHom_mem_quotientPointsSubgroup H J.normalizer A g) A (𝟙 A) (ι n)
  rw [hmem, map_mul, map_mul, map_inv]
  simpa only [HopfAlgebra.mapPoints_id, ConcreteCategory.id_apply] using hg.mp ((hmem n).mp hn)

/-- A closed subgroup of the normalizer of `J` meets the subgroup cut out by `J`
in a normal subgroup. -/
theorem isNormal_map_of_normalizer_le {I J : HopfIdeal k H} (h : J.normalizer ≤ I) :
    (J.map (CommHopfAlgCat.mkQuotient H I).hom).IsNormal := by
  have hm := (isNormal_map_normalizer J).map (CommHopfAlgCat.quotientMapOfLe H h).hom
  rw [map_map] at hm
  rw [← CommHopfAlgCat.mkQuotient_comp_quotientMapOfLe H h]
  exact hm

/-- **The normalizer is the largest subgroup in which `K` is normal.** If `K` is contained in a
closed subgroup `L`, cut out by `I ≤ J`, and the image of `J` in `H ⧸ I` is normal, then `L` is
contained in `N_G(K)`. -/
theorem normalizer_le_of_isNormal_map {I J : HopfIdeal k H} (hIJ : I ≤ J)
    (hJ : (J.map (CommHopfAlgCat.mkQuotient H I).hom).IsNormal) : J.normalizer ≤ I := by
  rw [le_iff_forall_quotientPointsSubgroup_le]
  intro A g hg
  have hφg (C : CommAlgCat.{v} k) (φ : A ⟶ C) :
      HopfAlgebra.mapPoints φ g ∈ CommHopfAlgCat.quotientPointsSubgroup H I C :=
    CommHopfAlgCat.mapPoints_mem_quotientPointsSubgroup H I φ hg
  -- Conjugation by a point of `L` preserves the points of `K`, since `K` is normal in `L`.
  have hconj (C : CommAlgCat.{v} k) (x : WithConv (H →ₐ[k] C))
      (hx : x ∈ CommHopfAlgCat.quotientPointsSubgroup H I C) (h' : HopfAlgebra.points (H := H) C)
      (hh' : h' ∈ CommHopfAlgCat.quotientPointsSubgroup H J C) :
      x * h' * x⁻¹ ∈ CommHopfAlgCat.quotientPointsSubgroup H J C := by
    have hnormal := (CommHopfAlgCat.isNormal_iff_quotientPointsSubgroup_normal _ _).mp hJ C
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨h'', rfl⟩ := CommHopfAlgCat.quotientPointsSubgroup_le_of_le H hIJ C hh'
    have hmem (m : HopfAlgebra.points (H := CommHopfAlgCat.quotient H I) C) :
        m ∈ CommHopfAlgCat.quotientPointsSubgroup _ (J.map (CommHopfAlgCat.mkQuotient H I).hom) C ↔
          CommHopfAlgCat.quotientPointsHom H I C m ∈
            CommHopfAlgCat.quotientPointsSubgroup H J C :=
      (CommHopfAlgCat.mkQuotient H I).mem_quotientPointsSubgroup_map_iff_of_eq_mkQuotient
        rfl J C m
    have := hnormal.conj_mem h'' ((hmem h'').mpr hh') x'
    rw [hmem, map_mul, map_mul, map_inv] at this
    exact this
  refine mem_quotientPointsSubgroup_normalizer_of_conj_mem.{u, v, v} J A g
    (fun C φ h hh ↦ hconj C _ (hφg C φ) h hh) (fun C φ h hh ↦ ?_)
  simpa only [inv_inv] using hconj C _ (inv_mem (hφg C φ)) h hh

/-- **The rational points of the normalizer.** A rational point `g` lies in the normalizer of
the closed subgroup cut out by `J` exactly when conjugation by `g` fixes `J`. -/
theorem mem_quotientPointsSubgroup_normalizer_iff_conjugate_eq (J : HopfIdeal k H)
    (g : WithConv (H →ₐ[k] k)) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup H J.normalizer (CommAlgCat.of k k) ↔
      J.conjugate g = J := by
  -- The points criterion tests value algebras in universe `max u v`, so lift `k` there.
  let ι : k →ₐ[k] ULift.{v} k := ULift.algEquiv.symm.toAlgHom
  have hι : Function.Injective ι := ULift.algEquiv.symm.injective
  rw [← CommHopfAlgCat.mapValue_mem_quotientPointsSubgroup_iff H _ hι,
    mem_quotientPointsSubgroup_normalizer_iff.{u, v, u}]
  -- Over any value algebra, the image of `g` is its extension along the structure map.
  have hφ (C : CommAlgCat.{max u v} k) (φ : CommAlgCat.of k (ULift.{v} k) ⟶ C) :
      HopfAlgebra.mapPoints φ (AlgHom.mapValue ι g) = AlgHom.mapValue (Algebra.ofId k C) g := by
    rw [HopfAlgebra.mapPoints_apply, AlgHom.mapValue_apply, AlgHom.mapValue_apply,
      ofConv_toConv, ← AlgHom.comp_assoc, Subsingleton.elim (φ.hom.comp ι) (Algebra.ofId k C)]
  -- Destruct the bundle so the type-level conjugation API uses the same bundled algebra.
  cases H
  constructor
  · intro hN
    refine (eq_conjugate_of_forall_mem_iff g fun C x ↦ ?_).symm
    -- Test a point with values in universe `v` after lifting it to universe `max u v`.
    obtain ⟨C⟩ := C
    let χ : C →ₐ[k] ULift.{u} C := ULift.algEquiv.symm.toAlgHom
    have hχ : Function.Injective χ := ULift.algEquiv.symm.injective
    have hg : AlgHom.mapValue χ (AlgHom.mapValue (Algebra.ofId k C) g) =
        AlgHom.mapValue (Algebra.ofId k (ULift.{u} C)) g := by
      rw [AlgHom.mapValue_apply, AlgHom.mapValue_apply, AlgHom.mapValue_apply, ofConv_toConv,
        ← AlgHom.comp_assoc, Subsingleton.elim (χ.comp (Algebra.ofId k C))]
    rw [← CommHopfAlgCat.mapValue_mem_quotientPointsSubgroup_iff _ J hχ,
      ← CommHopfAlgCat.mapValue_mem_quotientPointsSubgroup_iff _ J hχ, map_mul, map_mul, map_inv,
      hg, ← hφ (CommAlgCat.of k (ULift.{u} C))
        (CommAlgCat.ofHom ((Algebra.ofId k _).comp ULift.algEquiv.toAlgHom))]
    exact (hN _ _ _).symm
  · intro hg C φ h
    rw [hφ, ← CommHopfAlgCat.pointConjugation_mem_conjugate_iff J g C h, hg]

/-- **The normalizer is the whole group exactly when the subgroup is normal.** -/
theorem normalizer_eq_bot_iff (J : HopfIdeal k H) : J.normalizer = ⊥ ↔ J.IsNormal := by
  rw [CommHopfAlgCat.isNormal_iff_quotientPointsSubgroup_normal]
  constructor
  · intro hN A
    refine ⟨fun h hh g ↦ ?_⟩
    have hg : g ∈ CommHopfAlgCat.quotientPointsSubgroup H J.normalizer A := by
      rw [hN, CommHopfAlgCat.quotientPointsSubgroup_bot]
      exact Subgroup.mem_top g
    rw [mem_quotientPointsSubgroup_normalizer_iff.{u, v, v}] at hg
    simpa only [HopfAlgebra.mapPoints_id, ConcreteCategory.id_apply] using (hg A (𝟙 A) h).mp hh
  · intro hJ
    refine eq_of_forall_quotientPointsSubgroup_eq fun A ↦ ?_
    rw [CommHopfAlgCat.quotientPointsSubgroup_bot, eq_top_iff]
    intro g _
    refine mem_quotientPointsSubgroup_normalizer_of_conj_mem.{u, v, v} J A g
      (fun C _ h hh ↦ (hJ C).conj_mem h hh _) (fun C φ h hh ↦ ?_)
    simpa only [inv_inv] using (hJ C).conj_mem h hh (HopfAlgebra.mapPoints φ g)⁻¹

/-- The normalizer of a normal subgroup is the whole group. -/
theorem IsNormal.normalizer_eq_bot {J : HopfIdeal k H} (hJ : J.IsNormal) : J.normalizer = ⊥ :=
  (normalizer_eq_bot_iff J).mpr hJ

/-- The whole group is its own normalizer: `N_G(G) = G`. -/
@[simp]
theorem normalizer_bot : (⊥ : HopfIdeal k H).normalizer = ⊥ :=
  isNormal_bot.normalizer_eq_bot

/-- The normalizer of the trivial subgroup is the whole group: `N_G(1) = G`. -/
@[simp]
theorem normalizer_augmentation : (augmentation k H).normalizer = ⊥ := by
  refine IsNormal.normalizer_eq_bot ((CommHopfAlgCat.isNormal_iff_quotientPointsSubgroup_normal
    H _).mpr fun A ↦ ⟨fun h hh g ↦ ?_⟩)
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_augmentation_iff] at hh ⊢
  rw [hh, mul_one, mul_inv_cancel]

end Points

section Functoriality

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{v} k}

/-- **Conjugation equivariance of the normalizer.** For a rational point `g` and the closed
subgroup `K` cut out by `J`, the normalizer of the conjugate `gKg⁻¹` is the conjugate of the
normalizer: `N_G(gKg⁻¹) = g N_G(K) g⁻¹`. -/
theorem normalizer_conjugate (J : HopfIdeal k H) (g : WithConv (H →ₐ[k] k)) :
    (J.conjugate g).normalizer = J.normalizer.conjugate g := by
  refine eq_of_forall_quotientPointsSubgroup_eq fun A ↦ Subgroup.ext fun x ↦ ?_
  rw [← CommHopfAlgCat.extendPoint_inv_mul_mul_mem_quotientPointsSubgroup_iff_mem_conjugate,
    mem_quotientPointsSubgroup_normalizer_iff.{u, v, v},
    mem_quotientPointsSubgroup_normalizer_iff.{u, v, v}]
  refine forall₂_congr fun C ψ ↦ ?_
  rw [map_mul, map_mul, map_inv, HopfAlgebra.mapPoints_extendPoint]
  set e := HopfAlgebra.extendPoint H C g
  set y := HopfAlgebra.mapPoints ψ x
  -- Reindex the points of `G(C)` by conjugation with the image `e` of `g`; a point `h` of `gKg⁻¹`
  -- corresponds to the point `e⁻¹ h e` of `K`.
  rw [← (MulAut.conj e).toEquiv.forall_congr_right]
  refine forall_congr' fun h ↦ ?_
  rw [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply,
    ← CommHopfAlgCat.extendPoint_inv_mul_mul_mem_quotientPointsSubgroup_iff_mem_conjugate,
    ← CommHopfAlgCat.extendPoint_inv_mul_mul_mem_quotientPointsSubgroup_iff_mem_conjugate]
  have h₁ : e⁻¹ * (e * h * e⁻¹) * e = h := by group
  have h₂ : e⁻¹ * (y * (e * h * e⁻¹) * y⁻¹) * e = e⁻¹ * y * e * h * (e⁻¹ * y * e)⁻¹ := by group
  rw [h₁, h₂]

/-- Pulling a point back along a coordinate morphism commutes with changing the value algebra. -/
private theorem mapPoints_mapDomain {K : _root_.CommHopfAlgCat.{v} k} (φ : H ⟶ K)
    {A C : CommAlgCat.{v} k} (ψ : A ⟶ C) (g : HopfAlgebra.points (H := K) A) :
    HopfAlgebra.mapPoints ψ (BialgHom.mapDomain (A := A) φ.hom g) =
      BialgHom.mapDomain (A := C) φ.hom (HopfAlgebra.mapPoints ψ g) :=
  (DFunLike.congr_fun (BialgHom.mapValue_mapDomain φ.hom ψ.hom) g).symm

/-- **The inverse image of the normalizer normalizes the inverse image.** Let `f : G' → G` be the
homomorphism with coordinate morphism `φ : H ⟶ K`, and `N ⊆ G` the closed subgroup cut out by
`J`. Then `f⁻¹(N_G(N)) ⊆ N_{G'}(f⁻¹(N))`; on defining ideals, inverse images are images under
`φ` and inclusions are reversed. -/
theorem normalizer_map_le {K : _root_.CommHopfAlgCat.{v} k} (φ : H ⟶ K) (J : HopfIdeal k H) :
    (J.map φ.hom).normalizer ≤ J.normalizer.map φ.hom := by
  rw [le_iff_forall_quotientPointsSubgroup_le]
  intro A g hg
  rw [CommHopfAlgCat.quotientPointsSubgroup_map_eq_comap, Subgroup.mem_comap,
    mem_quotientPointsSubgroup_normalizer_iff.{u, v, v}] at hg
  rw [mem_quotientPointsSubgroup_normalizer_iff.{u, v, v}]
  intro C ψ h
  rw [CommHopfAlgCat.quotientPointsSubgroup_map_eq_comap, Subgroup.mem_comap,
    Subgroup.mem_comap, map_mul, map_mul, map_inv, ← mapPoints_mapDomain]
  exact hg C ψ _

/-- **The normalizer in a closed subgroup.** Let `φ : H ⟶ K` be surjective, so that it identifies
`G' = Spec K` with a closed subgroup of `G = Spec H`, and let the closed subgroup `N` cut out by
`J` lie in `G'`, that is, `J` contains the kernel of `φ`. Then the normalizer of `N` in `G'` is
`G' ∩ N_G(N)`, cut out in `K` by the image of `J.normalizer`. In particular, for an isomorphism
`φ` the normalizer does not depend on the presentation of the ambient group. -/
theorem normalizer_map_of_surjective {K : _root_.CommHopfAlgCat.{v} k} (φ : H ⟶ K)
    (hφ : Function.Surjective φ.hom) {J : HopfIdeal k H} (hJ : kerOfSurjective φ.hom hφ ≤ J) :
    (J.map φ.hom).normalizer = J.normalizer.map φ.hom := by
  refine le_antisymm (normalizer_map_le φ J) ?_
  rw [le_iff_forall_quotientPointsSubgroup_le]
  intro A g hg
  rw [CommHopfAlgCat.quotientPointsSubgroup_map_eq_comap, Subgroup.mem_comap]
  rw [mem_quotientPointsSubgroup_normalizer_iff.{u, v, v}] at hg
  -- Every point of `N` is a point of `G'`.
  have hrange (C : CommAlgCat.{v} k) (x : HopfAlgebra.points (H := H) C)
      (hx : x ∈ CommHopfAlgCat.quotientPointsSubgroup H J C) :
      ∃ y, BialgHom.mapDomain (A := C) φ.hom y = x := by
    have := CommHopfAlgCat.quotientPointsSubgroup_le_of_le H hJ C hx
    rwa [quotientPointsSubgroup_kerOfSurjective_eq_range] at this
  -- So conjugation by a point of `G'` carrying `f⁻¹(N)` into itself carries `N` into itself.
  have hconj (C : CommAlgCat.{v} k) (a : HopfAlgebra.points (H := K) C)
      (ha : ∀ y, y ∈ CommHopfAlgCat.quotientPointsSubgroup K (J.map φ.hom) C →
        a * y * a⁻¹ ∈ CommHopfAlgCat.quotientPointsSubgroup K (J.map φ.hom) C)
      (x : HopfAlgebra.points (H := H) C)
      (hx : x ∈ CommHopfAlgCat.quotientPointsSubgroup H J C) :
      BialgHom.mapDomain (A := C) φ.hom a * x * (BialgHom.mapDomain (A := C) φ.hom a)⁻¹ ∈
        CommHopfAlgCat.quotientPointsSubgroup H J C := by
    obtain ⟨y, rfl⟩ := hrange C x hx
    have hy : y ∈ CommHopfAlgCat.quotientPointsSubgroup K (J.map φ.hom) C := by
      rwa [CommHopfAlgCat.quotientPointsSubgroup_map_eq_comap, Subgroup.mem_comap]
    have := ha y hy
    rwa [CommHopfAlgCat.quotientPointsSubgroup_map_eq_comap, Subgroup.mem_comap, map_mul, map_mul,
      map_inv] at this
  refine mem_quotientPointsSubgroup_normalizer_of_conj_mem.{u, v, v} J A _
    (fun C ψ x hx ↦ ?_) (fun C ψ x hx ↦ ?_)
  · rw [mapPoints_mapDomain]
    exact hconj C _ (fun y hy ↦ (hg C ψ y).mp hy) x hx
  · set b := HopfAlgebra.mapPoints ψ g
    rw [mapPoints_mapDomain]
    have hb := hconj C b⁻¹ (fun y hy ↦ ?_) x hx
    · rwa [map_inv, inv_inv] at hb
    refine (hg C ψ (b⁻¹ * y * b⁻¹⁻¹)).mpr ?_
    rwa [inv_inv, mul_assoc, mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]

end Functoriality

end

end HopfIdeal

end TauCeti
