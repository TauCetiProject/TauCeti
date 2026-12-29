/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.CenterQuotient
public import TauCeti.Geometry.Shimura.ShimuraData.Pure

/-!
# The Shimura axioms on an adjoint group

For a homomorphism `S → A_ℝ` from the Deligne torus to a rational group `A` that is its own
adjoint group, the axioms SV1–SV3 can be stated without passing to the quotient of `A` by its
center. This file states them in this form and shows that they are invariant under conjugation and
under isomorphisms of `A`. A full conjugacy class with one member satisfying them defines a pure
Shimura datum on the adjoint group `G^ad = G/Z(G)` of a reductive group `G`.

## Main declarations

* `TauCeti.Shimura.IsAdjointShimuraHom`: the conditions SV1–SV3 on a homomorphism from the Deligne
  torus to the real extension of a rational adjoint group.
* `TauCeti.Shimura.PureDatum.ofAdjoint`: the pure Shimura datum on the adjoint group of a reductive
  group defined by a full conjugacy class with a member satisfying SV1–SV3.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, Definitions 4.4
  and 5.5.
-/

public section

open CategoryTheory

namespace TauCeti.Shimura

noncomputable section

local notation "S₀" => CommHopfAlgCat.of ℝ DeligneTorus.S
local notation "Fℝ" => CommHopfAlgCat.baseChangeFunctor (k := ℚ) (K := ℝ)

/-- The conjugation action on homomorphisms into a real scalar extension. This instance lets
instance search find the existing action although the coordinate algebra is a scalar extension. It is
scoped to `TauCeti.Shimura`, where the statements about conjugates of such homomorphisms use it. -/
scoped instance instMulActionBaseChangeHom {A : CommHopfAlgCat.{0} ℚ} {B : CommHopfAlgCat ℝ} :
    MulAction (WithConv (CommHopfAlgCat.baseChange (K := ℝ) A →ₐ[ℝ] ℝ))
      (CommHopfAlgCat.baseChange (K := ℝ) A ⟶ B) :=
  CommHopfAlgCat.instMulActionHom (H := CommHopfAlgCat.baseChange (K := ℝ) A) (L := B)

/-- The conditions SV1–SV3 on a homomorphism `S → A_ℝ` from the Deligne torus to the real extension
of a rational group `A`, without passing to the quotient of `A` by its center. They are the axioms
of a connected Shimura datum when `A` is the adjoint group of a semisimple group. -/
structure IsAdjointShimuraHom {A : FiniteTypeCommHopfAlgCat.{0, 0} ℚ}
    (h : CommHopfAlgCat.baseChange (K := ℝ) A.obj ⟶ S₀) : Prop where
  /-- SV1: only the types `(-1, 1)`, `(0, 0)` and `(1, -1)` occur in the Lie algebra. -/
  sv1 : DeligneTorus.HasShimuraAdjointHodgeTypes h
  /-- SV2: conjugation by the image of `i` is a Cartan involution. -/
  sv2 : DeligneTorus.IsCartanInvolutionAtI h
  /-- SV3: the homomorphism is nontrivial on every nontrivial rational quotient. -/
  sv3 : IsNontrivialOnRationalQuotients h

namespace IsAdjointShimuraHom

variable {A B : FiniteTypeCommHopfAlgCat.{0, 0} ℚ}
  {h : CommHopfAlgCat.baseChange (K := ℝ) A.obj ⟶ S₀}

/-- The conditions SV1–SV3 are invariant under conjugation by real points. -/
@[simp]
theorem smul_iff (g : WithConv (CommHopfAlgCat.baseChange (K := ℝ) A.obj →ₐ[ℝ] ℝ)) :
    IsAdjointShimuraHom (A := A) (g • h) ↔ IsAdjointShimuraHom h := by
  have key (g : WithConv (CommHopfAlgCat.baseChange (K := ℝ) A.obj →ₐ[ℝ] ℝ))
      {h : CommHopfAlgCat.baseChange (K := ℝ) A.obj ⟶ S₀} (hh : IsAdjointShimuraHom h) :
      IsAdjointShimuraHom (A := A) (g • h) := by
    rw [CommHopfAlgCat.smul_hom_def]
    exact ⟨(DeligneTorus.HasShimuraAdjointHodgeTypes.innerConjugationIso_iff g).mpr hh.sv1,
      DeligneTorus.IsCartanInvolutionAtI.innerConjugationIso_iff.mpr hh.sv2,
      (IsNontrivialOnRationalQuotients.innerConjugationIso_iff _ _).mpr hh.sv3⟩
  exact ⟨fun hh ↦ inv_smul_smul g h ▸ key g⁻¹ hh, key g⟩

/-- The conditions SV1–SV3 are invariant under isomorphisms of the rational group. -/
@[simp]
theorem baseChangeMap_iso_hom_comp_iff (e : B.obj ≅ A.obj) :
    IsAdjointShimuraHom (A := B) (CommHopfAlgCat.baseChangeMap e.hom ≫ h) ↔
      IsAdjointShimuraHom h :=
  have h₁ := DeligneTorus.HasShimuraAdjointHodgeTypes.iso_hom_comp_iff ((Fℝ).mapIso e) (h := h)
  have h₂ := DeligneTorus.IsCartanInvolutionAtI.iso_hom_comp_iff (e := (Fℝ).mapIso e) (h := h)
  have h₃ := IsNontrivialOnRationalQuotients.baseChangeMap_iso_hom_comp_iff e (h := h)
  ⟨fun hh ↦ ⟨h₁.mp hh.sv1, h₂.mp hh.sv2, h₃.mp hh.sv3⟩,
    fun hh ↦ ⟨h₁.mpr hh.sv1, h₂.mpr hh.sv2, h₃.mpr hh.sv3⟩⟩

/-- If one member of a full real conjugacy class satisfies SV1–SV3, then every member does. -/
theorem of_mem_orbit
    {X : ShimuraData.ConjugacyClass (CommHopfAlgCat.baseChange (K := ℝ) A.obj)}
    {h' : CommHopfAlgCat.baseChange (K := ℝ) A.obj ⟶ S₀} (hh : IsAdjointShimuraHom h)
    (hX : h ∈ X.orbit) (hX' : h' ∈ X.orbit) : IsAdjointShimuraHom h' := by
  obtain ⟨g, rfl⟩ := ShimuraData.ConjugacyClass.ofHom_eq_ofHom_iff.mp
    ((ShimuraData.ConjugacyClass.mem_orbit_iff.mp hX').trans
      (ShimuraData.ConjugacyClass.mem_orbit_iff.mp hX).symm)
  exact (smul_iff g).mpr hh

end IsAdjointShimuraHom

/-- **The pure Shimura datum on the adjoint group** `G^ad = G/Z(G)` of a reductive group defined by
a full `G^ad(ℝ)`-conjugacy class with a member satisfying SV1–SV3. -/
-- The class lies over the center quotient of `G`, so the groups of data defined by this
-- constructor must reduce to it.
@[expose, simps G X]
def PureDatum.ofAdjoint (G : ReductiveCommHopfAlgCat.{0} ℚ)
    (X : ShimuraData.ConjugacyClass (CommHopfAlgCat.baseChange (K := ℝ) G.obj.centerQuotient.obj))
    (hX : ∃ h ∈ X.orbit, IsAdjointShimuraHom h) : PureDatum :=
  have key (x : X.orbit) : IsAdjointShimuraHom x.val ∧
      IsAdjointShimuraHom (A := G.obj.centerQuotient.centerQuotient)
        (CommHopfAlgCat.baseChangeMap G.obj.centerQuotient.centerQuotientι ≫ x.val) := by
    obtain ⟨h, hmem, hh⟩ := hX
    have := G.property.isIso_centerQuotientι_centerQuotient
    have hx := hh.of_mem_orbit hmem x.property
    exact ⟨hx, (IsAdjointShimuraHom.baseChangeMap_iso_hom_comp_iff
      (B := G.obj.centerQuotient.centerQuotient)
      (asIso G.obj.centerQuotient.centerQuotientι)).mpr hx⟩
  { G := ⟨G.obj.centerQuotient, G.property.semisimple_centerQuotient.reductive⟩
    X := X
    sv1 x := (key x).1.sv1
    sv2 x := (key x).2.sv2
    sv3 x := (key x).2.sv3 }

end

end TauCeti.Shimura
