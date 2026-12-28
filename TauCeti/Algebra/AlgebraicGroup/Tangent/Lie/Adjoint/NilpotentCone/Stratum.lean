/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.NilpotentCone.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Sl2Triple.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.Representation.Orbit.Corestrict
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.WeightedDiagram

/-!
# The nilpotent stratum of a point

Let `G = Spec H` be an affine group of finite type over an algebraically closed field `k` of
characteristic zero, whose Lie algebra `𝔤` has nondegenerate Killing form. Let `s ∈ G(k)`, and let
`q ∈ k` not be a root of unity. The elements of the eigenspace

  `𝔤_q = {x ∈ 𝔤 | Ad(s) x = q x}`

are nilpotent, so `𝔤_q` meets only finitely many adjoint orbits of `G`. Hence one of these orbits is
the greatest: it meets `𝔤_q`, and its closure contains `𝔤_q`. This is the **nilpotent stratum** of
`s` relative to `q` (`TauCeti.HopfAlgebra.nilpotentStratum`).

The stratum is defined for every finite-type group over an algebraically closed field and for every
scalar `q`: it is the zero orbit if no orbit that meets `𝔤_q` is the greatest. For example,
`𝔤_1 = 𝔤` for `s = 1`, and if `𝔤 ≠ 0` then no orbit is dense in `𝔤`. With this convention the
stratum depends only on the orbits that meet `𝔤_q`, and it is always nilpotent.

For semisimple `s` the centralizer `G(s)` has an open orbit in `𝔤_q`, and the stratum of `s` is the
`G`-orbit that contains it (`TauCeti.HopfAlgebra.nilpotentStratum_eq_mk_of_isTop`). In the example
to keep in mind, `G` is the dual group of a split adjoint group over a local field with residue
field of `q` elements, and `s` is the Satake class of a spherical representation. Then the stratum
of `s` is the nilpotent orbit of the Langlands parameter of the Aubert–Zelevinsky dual of that
representation. The strata partition the spherical dual, and each of them contains a distinguished
point: if `(h, e, f)` is an `sl₂` triple with cocharacter `μ`, then `μ(q ^ (1 / 2))` lies in the
stratum of the orbit of `e` (`IsSl2Triple.nilpotentStratum_pointsHom_cocharacter`).

## Main definitions

* `TauCeti.HopfAlgebra.nilpotentStratum`: the nilpotent stratum of a point.

## Main results

* `TauCeti.HopfAlgebra.nilpotentStratum_eq_of_isGreatest`,
  `TauCeti.HopfAlgebra.isGreatest_nilpotentStratum`,
  `TauCeti.HopfAlgebra.nilpotentStratum_eq_iff`: the stratum is the greatest orbit that meets `𝔤_q`,
  and there is one if `q` is not a root of unity.
* `TauCeti.HopfAlgebra.nilpotentStratum_eq_mk_of_isTop`: it is the saturation of the dense orbit of
  a subgroup that acts on `𝔤_q`, if there is one.
* `TauCeti.HopfAlgebra.isNilpotentAd_nilpotentStratum`,
  `TauCeti.HopfAlgebra.nilpotentStratum_eq_mk_zero_iff`: it is a nilpotent orbit, and if `q` is not
  a root of unity, then it is zero exactly when `q` is not an eigenvalue of `Ad(s)`.
* `TauCeti.HopfAlgebra.nilpotentStratum_one`: the stratum of the identity is zero.
* `TauCeti.HopfAlgebra.nilpotentStratum_mul_mul_inv`,
  `TauCeti.HopfAlgebra.nilpotentStratum_mul_of_isCentralPoint`: it depends only on the conjugacy
  class of `s`, up to central points.
* `IsSl2Triple.nilpotentStratum_pointsHom_cocharacter`: the stratum of the distinguished point of an
  `sl₂` triple.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §8.1.
* D. Kazhdan, G. Lusztig, *Proof of the Deligne–Langlands conjecture for Hecke algebras*, Invent.
  Math. 87 (1987), 153–215.
-/

public section

open TauCeti TauCeti.Cocharacter TauCeti.Comodule WithConv

universe u

attribute [local instance] Derivation.adjointComodule

namespace TauCeti.HopfAlgebra

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [_root_.HopfAlgebra k H]
  [Algebra.FiniteType k H]

local notation "𝔤" => Module.Dual k (Bialgebra.CotangentSpace k H)

open Classical in
/-- **The nilpotent stratum of a point** `s` relative to a scalar `q`: the greatest adjoint orbit
that meets the `q`-eigenspace of `Ad(s)`, if there is one, and the zero orbit otherwise. If the
Killing form is nondegenerate in characteristic zero and `q` is not a root of unity, then there is a
greatest orbit (`TauCeti.HopfAlgebra.isGreatest_nilpotentStratum`). For semisimple `s` it is the
orbit of a generic element of this eigenspace. -/
noncomputable def nilpotentStratum (s : WithConv (H →ₐ[k] k)) (q : k) : VectorOrbit k H 𝔤 :=
  if h : ∃ O : VectorOrbit k H 𝔤, IsGreatest (VectorOrbit.mk ''
    ((basePointsRepresentation 𝔤 s).eigenspace q : Set 𝔤)) O then h.choose else VectorOrbit.mk 0

variable {s s' : WithConv (H →ₐ[k] k)} {q q' : k}

/-- If an orbit is the greatest one that meets the `q`-eigenspace of `Ad(s)`, then it is the
nilpotent stratum of `s`. -/
theorem nilpotentStratum_eq_of_isGreatest {O : VectorOrbit k H 𝔤}
    (h : IsGreatest (VectorOrbit.mk '' ((basePointsRepresentation 𝔤 s).eigenspace q : Set 𝔤)) O) :
    nilpotentStratum s q = O := by
  have h' : ∃ O : VectorOrbit k H 𝔤, IsGreatest _ O := ⟨O, h⟩
  rw [nilpotentStratum, dite_eq_left h']
  exact h'.choose_spec.unique h

/-- If none of the orbits that meet the `q`-eigenspace of `Ad(s)` is the greatest, then the
nilpotent stratum of `s` is the zero orbit by definition. -/
theorem nilpotentStratum_eq_mk_zero_of_not_exists_isGreatest
    (h : ¬∃ O : VectorOrbit k H 𝔤, IsGreatest (VectorOrbit.mk ''
      ((basePointsRepresentation 𝔤 s).eigenspace q : Set 𝔤)) O) :
    nilpotentStratum s q = VectorOrbit.mk 0 :=
  dite_eq_right h

/-- **The stratum is the saturation of a dense orbit.** Let `G' → G` be a homomorphism of affine
groups of finite type, for example the inclusion of the centralizer of `s`, that preserves the
`q`-eigenspace of `Ad(s)`. If the orbit of `x` is the greatest orbit of `G'` in this eigenspace, for
example a dense one, then the nilpotent stratum of `s` is the orbit of `x`. -/
theorem nilpotentStratum_eq_mk_of_isTop {K : Type u} [CommRing K] [_root_.HopfAlgebra k K]
    [Algebra.FiniteType k K] (f : H →ₐc[k] K)
    (W : letI : Comodule k K 𝔤 := Corestrict f.toCoalgHom
      Subcomodule k K 𝔤)
    (hW : (W : Set 𝔤) = (basePointsRepresentation 𝔤 s).eigenspace q) {x : 𝔤} (hx : x ∈ W)
    (h : letI : Comodule k K 𝔤 := Corestrict f.toCoalgHom
      IsTop (VectorOrbit.mk ⟨x, hx⟩ : VectorOrbit k K W)) :
    nilpotentStratum s q = VectorOrbit.mk x :=
  nilpotentStratum_eq_of_isGreatest (hW ▸ f.isGreatest_image_vectorOrbit_mk_of_isTop W hx h)

/-- The nilpotent stratum is a nilpotent orbit. -/
theorem isNilpotentAd_nilpotentStratum (s : WithConv (H →ₐ[k] k)) (q : k) :
    (nilpotentStratum s q).IsNilpotentAd := by
  by_cases h : ∃ O : VectorOrbit k H 𝔤, IsGreatest (VectorOrbit.mk ''
    ((basePointsRepresentation 𝔤 s).eigenspace q : Set 𝔤)) O
  · -- The zero vector lies in the eigenspace, and so in the closure of the greatest orbit.
    obtain ⟨O, hO⟩ := h
    rw [nilpotentStratum_eq_of_isGreatest hO]
    exact (VectorOrbit.isNilpotentAd_iff_of_le (hO.2 (Set.mem_image_of_mem _ (zero_mem _)))).mp
      VectorOrbit.isNilpotentAd_mk_zero
  · rw [nilpotentStratum_eq_mk_zero_of_not_exists_isGreatest h]
    exact VectorOrbit.isNilpotentAd_mk_zero

/-- If a rational point carries the `q`-eigenspace of `Ad(s)` to the `q'`-eigenspace of `Ad(s')`,
then `s` and `s'` have the same nilpotent stratum, relative to `q` and `q'` respectively. -/
theorem nilpotentStratum_eq_of_map_eigenspace_eq (x : WithConv (H →ₐ[k] k))
    (h : ((basePointsRepresentation 𝔤 s).eigenspace q).map (basePointsRepresentation 𝔤 x) =
      (basePointsRepresentation 𝔤 s').eigenspace q') :
    nilpotentStratum s q = nilpotentStratum s' q' := by
  have key : (VectorOrbit.mk '' ((basePointsRepresentation 𝔤 s').eigenspace q' : Set 𝔤) :
      Set (VectorOrbit k H 𝔤)) =
        VectorOrbit.mk '' ((basePointsRepresentation 𝔤 s).eigenspace q : Set 𝔤) := by
    rw [← h, Submodule.map_coe, Set.image_image]
    simp only [VectorOrbit.mk_basePointsRepresentation]
  rw [nilpotentStratum, nilpotentStratum, key]

/-- The nilpotent stratum depends only on the conjugacy class of the point. -/
@[simp]
theorem nilpotentStratum_mul_mul_inv (s x : WithConv (H →ₐ[k] k)) (q : k) :
    nilpotentStratum (x * s * x⁻¹) q = nilpotentStratum s q := by
  refine (nilpotentStratum_eq_of_map_eigenspace_eq x (Submodule.ext fun y ↦ ?_)).symm
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff] at hz
    simp [hz]
  · intro hy
    refine ⟨basePointsRepresentation 𝔤 x⁻¹ y, ?_, Representation.self_inv_apply _ x y⟩
    rw [Module.End.mem_eigenspace_iff, map_mul, map_mul] at hy
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, ← map_smul, ← hy]
    simp

/-- Multiplying a point by a central point does not change its nilpotent stratum. -/
theorem nilpotentStratum_mul_of_isCentralPoint {z : WithConv (H →ₐ[k] k)} (hz : IsCentralPoint z)
    (s : WithConv (H →ₐ[k] k)) (q : k) :
    nilpotentStratum (z * s) q = nilpotentStratum s q := by
  rw [nilpotentStratum, nilpotentStratum, map_mul,
    Derivation.basePointsRepresentation_eq_one_of_isCentralPoint hz, one_mul]

section Killing

variable [LieAlgebra.IsKilling k (Module.Dual k (Bialgebra.CotangentSpace k H))]

/-- The nilpotent stratum of the identity is the zero orbit, relative to every scalar. -/
@[simp]
theorem nilpotentStratum_one (q : k) :
    nilpotentStratum (1 : WithConv (H →ₐ[k] k)) q = VectorOrbit.mk 0 := by
  by_cases h : ∃ O : VectorOrbit k H 𝔤, IsGreatest (VectorOrbit.mk ''
    ((basePointsRepresentation 𝔤 (1 : WithConv (H →ₐ[k] k))).eigenspace q : Set 𝔤)) O
  swap
  · exact nilpotentStratum_eq_mk_zero_of_not_exists_isGreatest h
  obtain ⟨O, hO⟩ := h
  rw [nilpotentStratum_eq_of_isGreatest hO]
  obtain ⟨x, hx, rfl⟩ := hO.1
  rcases eq_or_ne x 0 with rfl | hx₀
  · rfl
  -- If the eigenspace is not zero, then it is `𝔤`, and all elements of `𝔤` are nilpotent.
  have hq : q = 1 := smul_left_injective k hx₀ <| by
    simpa using (Module.End.mem_eigenspace_iff.mp hx).symm
  have hx' := isNilpotentAd_nilpotentStratum (1 : WithConv (H →ₐ[k] k)) q
  rw [nilpotentStratum_eq_of_isGreatest hO] at hx'
  have : LieRing.IsNilpotent 𝔤 := (LieAlgebra.isNilpotent_iff_forall (R := k)).mpr fun y ↦
    VectorOrbit.isNilpotentAd_mk_iff.mp <| hx'.of_le <| hO.2 <| Set.mem_image_of_mem _ <|
      Module.End.mem_eigenspace_iff.mpr (by simp [hq])
  have hx₁ : x ∈ (⊤ : LieIdeal k 𝔤) := LieSubmodule.mem_top x
  rw [LieAlgebra.HasTrivialRadical.eq_bot_of_isSolvable (⊤ : LieIdeal k 𝔤)] at hx₁
  exact absurd ((LieSubmodule.mem_bot x).mp hx₁) hx₀

variable [CharZero k]

/-- Among the adjoint orbits that meet the `q`-eigenspace of `Ad(s)`, one is the greatest. -/
theorem exists_isGreatest_image_mk_eigenspace (s : WithConv (H →ₐ[k] k)) (hq : ¬IsOfFinOrder q) :
    ∃ O : VectorOrbit k H 𝔤, IsGreatest (VectorOrbit.mk ''
      ((basePointsRepresentation 𝔤 s).eigenspace q : Set 𝔤)) O := by
  refine VectorOrbit.exists_isGreatest_image_mk (VectorOrbit.finite_setOf_isNilpotentAd.subset ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact VectorOrbit.isNilpotentAd_mk_iff.mpr
    (isNilpotent_ad_of_basePointsRepresentation_eq_smul hq (Module.End.mem_eigenspace_iff.mp hx))

/-- The nilpotent stratum of `s` is the greatest orbit that meets the `q`-eigenspace of `Ad(s)`. -/
theorem isGreatest_nilpotentStratum (s : WithConv (H →ₐ[k] k)) (hq : ¬IsOfFinOrder q) :
    IsGreatest (VectorOrbit.mk '' ((basePointsRepresentation 𝔤 s).eigenspace q : Set 𝔤))
      (nilpotentStratum s q) := by
  obtain ⟨O, hO⟩ := exists_isGreatest_image_mk_eigenspace s hq
  rwa [nilpotentStratum_eq_of_isGreatest hO]

/-- **Characterization of the nilpotent stratum.** -/
theorem nilpotentStratum_eq_iff (hq : ¬IsOfFinOrder q) {O : VectorOrbit k H 𝔤} :
    nilpotentStratum s q = O ↔
      IsGreatest (VectorOrbit.mk '' ((basePointsRepresentation 𝔤 s).eigenspace q : Set 𝔤)) O :=
  ⟨fun h ↦ h ▸ isGreatest_nilpotentStratum s hq, nilpotentStratum_eq_of_isGreatest⟩

/-- Every element of the `q`-eigenspace of `Ad(s)` lies in the closure of the stratum of `s`. -/
theorem mk_le_nilpotentStratum (hq : ¬IsOfFinOrder q) {x : 𝔤}
    (hx : basePointsRepresentation 𝔤 s x = q • x) : VectorOrbit.mk x ≤ nilpotentStratum s q :=
  (isGreatest_nilpotentStratum s hq).2
    (Set.mem_image_of_mem _ (Module.End.mem_eigenspace_iff.mpr hx))

/-- The nilpotent stratum of `s` is the zero orbit exactly when `q` is not an eigenvalue of
`Ad(s)`. -/
theorem nilpotentStratum_eq_mk_zero_iff (hq : ¬IsOfFinOrder q) :
    nilpotentStratum s q = VectorOrbit.mk 0 ↔
      (basePointsRepresentation 𝔤 s).eigenspace q = ⊥ := by
  rw [nilpotentStratum_eq_iff hq]
  exact ⟨fun h ↦ (Submodule.eq_bot_iff _).mpr fun x hx ↦
    VectorOrbit.mk_le_mk_zero_iff.mp (h.2 (Set.mem_image_of_mem _ hx)), fun h ↦ by simp [h]⟩

end Killing

end TauCeti.HopfAlgebra

namespace IsSl2Triple

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {h e f : Derivation k H (Bialgebra.CounitAlgebra k H k)}

/-- **The distinguished point of a nilpotent stratum.** Let `(h, e, f)` be an `sl₂` triple in the
Lie algebra of `G`, with cocharacter `μ`, and let `c` be a unit of infinite order. Then the
nilpotent stratum of `μ(c)` relative to `c ^ 2` is the orbit of `e`. -/
theorem nilpotentStratum_pointsHom_cocharacter (t : IsSl2Triple h e f) {c : kˣ}
    (hc : ¬IsOfFinOrder c) :
    HopfAlgebra.nilpotentStratum (pointsHom k t.cocharacter c) ((c : k) ^ 2) =
      VectorOrbit.mk (Derivation.cotangentDualLieEquiv.symm e) := by
  refine HopfAlgebra.nilpotentStratum_eq_of_isGreatest ?_
  have key := (t.mapLieEquiv (Derivation.cotangentDualLieEquiv (R := k) (H := H)).symm)
    |>.isGreatest_image_mk_eigenspace_two
  convert key using 3
  have h₁ := t.cocharacter.cocharacterWeightSpace_eq_eigenspace_pointsHom
    (Module.Dual k (Bialgebra.CotangentSpace k H)) hc 2
  have h₂ := t.adjointWeightSpace_cocharacter_eq_eigenspace 2
  rw [t.cocharacter.adjointWeightSpace_eq_cocharacterWeightSpace, h₁] at h₂
  simpa using h₂

end IsSl2Triple
