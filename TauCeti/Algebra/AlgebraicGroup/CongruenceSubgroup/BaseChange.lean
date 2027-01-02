/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.RingTheory.Flat.BaseChangeSubmodule

/-!
# Congruence subgroups and faithfully flat extensions

Let `G = Spec H` be an affine group over a commutative ring `R`, let `K` be a localization of `R`,
and let `S` be a faithfully flat `R`-algebra. Let `L` be a common extension of `K` and `S` such that
`S → L` is injective. The example to have in mind is an extension `S / R` of discrete valuation
rings, and the extension `L / K` of their fraction fields.

A point of `G(K)` defines a point of `G_S(L)`. This file shows that one can decide in `G_S(L)`
whether a point of `G(K)` comes from `G(R)`, or from a congruence subgroup of `G(R)`: the
coordinates of the point can be tested on any set of generators of the `S`-algebra `S ⊗[R] H`. These
need not come from `H`. For instance, `G_S` may have coordinates that `G` does not have.

## Main results

* `TauCeti.HopfAlgebra.mem_map_mapValue_congruenceSubgroup_iff_baseChangePointsMulEquiv`: the
  criterion for the congruence subgroup of level `J`.
* `TauCeti.HopfAlgebra.mem_range_mapValue_iff_baseChangePointsMulEquiv`: the criterion for `G(R)`.
-/

public section

open TensorProduct WithConv
open Coalgebra (counit)

namespace TauCeti.HopfAlgebra

variable {R K S L H : Type*} [CommRing R] [CommRing K] [Algebra R K] [CommRing S] [Algebra R S]
  [CommRing L] [Algebra S L] [Algebra R L] [Algebra K L] [IsScalarTower R S L] [IsScalarTower R K L]
  [Ring H] [_root_.HopfAlgebra R H] [Module.FaithfullyFlat R S] [FaithfulSMul S L]
  (M : Submonoid R) [IsLocalization M K] {s : Set (S ⊗[R] H)}

include M

/-- **Congruence subgroups and faithfully flat extensions.** Let `K` be a localization of `R`, and
`S` a faithfully flat `R`-algebra, both mapping to `L`, with `S → L` injective. A point of `G(K)` is
in the image of the congruence subgroup of level `J` of `G(R)` exactly when its image in `G_S(L)`
differs from the identity point by elements of `J S` on a set of generators of `S ⊗[R] H`. -/
theorem mem_map_mapValue_congruenceSubgroup_iff_baseChangePointsMulEquiv
    (hs : Algebra.adjoin S s = ⊤) {J : Ideal R}
    {g : WithConv (H →ₐ[R] K)} :
    g ∈ (congruenceSubgroup R H J).map
        (AlgHom.mapValue (Algebra.ofId R K) : WithConv (H →ₐ[R] R) →* _) ↔
      ∀ f ∈ s, ∃ a ∈ J.map (algebraMap R S), algebraMap S L a =
        (AlgHom.baseChangePointsMulEquiv (K := S)
          (AlgHom.mapValue (IsScalarTower.toAlgHom R K L) g)).ofConv f -
            algebraMap S L (counit f) := by
  have hL := FaithfulSMul.algebraMap_injective S L
  have hK : Function.Injective (algebraMap R K) := .of_comp (f := algebraMap K L) <| by
    rw [← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq, IsScalarTower.algebraMap_eq R S L]
    exact hL.comp (FaithfulSMul.algebraMap_injective R S)
  have h₁ := mem_map_mapValue_congruenceSubgroup_iff_of_adjoin_eq_top (φ := Algebra.ofId R K)
    hK (Algebra.adjoin_univ R H) (I := J) (g := g)
  have hs' : Algebra.adjoin S ((fun h : H ↦ (1 : S) ⊗ₜ[R] h) '' Set.univ) = ⊤ :=
    Algebra.TensorProduct.adjoin_one_tmul_image_eq_top _ (Algebra.adjoin_univ R H)
  have h₂ {s} (hs : Algebra.adjoin S s = ⊤) :=
    mem_map_mapValue_congruenceSubgroup_iff_of_adjoin_eq_top (φ := Algebra.ofId S L) hL hs
      (I := J.map (algebraMap R S)) (g := AlgHom.baseChangePointsMulEquiv (K := S)
        (AlgHom.mapValue (IsScalarTower.toAlgHom R K L) g))
  -- Membership in the group of level `J S` is tested on the generators `1 ⊗ h` instead of `s`.
  refine h₁.trans (Iff.trans ?_ ((h₂ hs').symm.trans (h₂ hs)))
  simp only [Set.forall_mem_image, Set.mem_univ, true_implies, Algebra.ofId_apply]
  refine forall_congr' fun h ↦ ?_
  have hc : (AlgHom.baseChangePointsMulEquiv (K := S)
      (AlgHom.mapValue (IsScalarTower.toAlgHom R K L) g)).ofConv (1 ⊗ₜ h) -
        algebraMap S L (counit (R := S) ((1 : S) ⊗ₜ[R] h)) =
          algebraMap K L (g.ofConv h - algebraMap R K (counit h)) := by
    simp [← IsScalarTower.algebraMap_apply, Algebra.smul_def]
  rw [hc]
  constructor
  · rintro ⟨a, ha, h⟩
    refine ⟨_, Ideal.mem_map_of_mem _ ha, ?_⟩
    rw [← h, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  · rintro ⟨a, ha, h⟩
    obtain ⟨r, hr⟩ := (Module.FaithfullyFlat.algebraMap_mem_range_algebraMap_iff M
      (S := S) (L := L)).1 ⟨a, h⟩
    refine ⟨r, ?_, hr⟩
    have hra : algebraMap R S r = a := hL <| by
      rw [h, ← hr, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    rwa [← J.comap_map_eq_self_of_faithfullyFlat (B := S), Ideal.mem_comap, hra]

/-- **Integral points and faithfully flat extensions.** Let `K` be a localization of `R`, and `S` a
faithfully flat `R`-algebra, both mapping to `L`, with `S → L` injective. A point of `G(K)` comes
from `G(R)` exactly when generators of the `S`-algebra `S ⊗[R] H` have values in `S` at its image
in `G_S(L)`. -/
theorem mem_range_mapValue_iff_baseChangePointsMulEquiv
    (hs : Algebra.adjoin S s = ⊤)
    {g : WithConv (H →ₐ[R] K)} :
    g ∈ (AlgHom.mapValue (Algebra.ofId R K) : WithConv (H →ₐ[R] R) →* _).range ↔
      ∀ f ∈ s, (AlgHom.baseChangePointsMulEquiv (K := S)
        (AlgHom.mapValue (IsScalarTower.toAlgHom R K L) g)).ofConv f ∈ (algebraMap S L).range := by
  rw [MonoidHom.range_eq_map, ← congruenceSubgroup_top,
    mem_map_mapValue_congruenceSubgroup_iff_baseChangePointsMulEquiv (S := S) (L := L) M hs,
    Ideal.map_top]
  refine forall₂_congr fun f _ ↦ ⟨fun ⟨b, _, hb⟩ ↦ ⟨b + counit f, by simp [hb]⟩,
    fun ⟨b, hb⟩ ↦ ⟨b - counit f, trivial, by simp [hb]⟩⟩

end TauCeti.HopfAlgebra
