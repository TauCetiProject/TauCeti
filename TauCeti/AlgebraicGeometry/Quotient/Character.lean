/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.NaturalAction
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.Action
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.Orbit
public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Basic
public import TauCeti.AlgebraicGeometry.Quotient.ComoduleAlgebra
public import TauCeti.AlgebraicGeometry.RationalPoint.Affine
import TauCeti.AlgebraicGeometry.AffineGroupScheme.FiniteType
import TauCeti.AlgebraicGeometry.GroupAction.LocallyClosed
import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Extremal
import TauCeti.AlgebraicGeometry.Morphisms.OverTensorUnit
import TauCeti.AlgebraicGeometry.Quotient.ClosedOrbit
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-!
# Characters of the algebra of coinvariants and closed orbits

Let `G = Spec H` be a linearly reductive group of finite type over an algebraically closed field
`k`, and let it act on affine schemes `Spec A` of finite type. A homomorphism `ψ : A^{co H} → k` of
algebras is a rational point of the affine quotient. This file describes the rational points
`q : A → k` of `Spec A` with a closed orbit
(`TauCeti.ComoduleAlgebra.HasClosedOrbit`) that lie above `ψ`, and extends such points along
equivariant maps.

## Main results

Under the hypotheses above:

* `TauCeti.ComoduleAlgebra.exists_hasClosedOrbit_comp_val_eq`: there is a point with closed orbit
  above each homomorphism `ψ : A^{co H} → k`.
* `TauCeti.ComoduleAlgebra.HasClosedOrbit.exists_pointAct_eq`: two points with closed orbits above
  the same `ψ` are translates of each other.
* `TauCeti.ComoduleAlgebra.exists_forall_existsUnique_hasClosedOrbit_comp_eq`: a nonempty family of
  homomorphisms `ψ i : (A i)^{co H} → k` has a member `i` and a point `q` with closed orbit above
  `ψ i` that extends uniquely along each equivariant map `A i → A j` that is compatible with `ψ i`
  and `ψ j`.

Two rational points have the same image in the affine quotient exactly when they agree on the
coinvariants (`AlgHom.projection_toSection_left_apply_eq_iff`).

## References

* G. Böckle, M. Harris, C. Khare, J. A. Thorne, arXiv:1609.03491v2, Proposition 3.2 and the proof of
  Theorem 4.5.
* J. Quast, *Deformations of G-valued pseudocharacters*, arXiv:2310.14886, Lemma 3.4 and the proof
  of Theorem 3.7.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry WithConv
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace TauCeti.ComoduleAlgebra

universe u v

/-- The affine group scheme `G = Spec H` over `Spec R`. -/
local notation "𝐆[" R ", " H "]" =>
  Grp.X (Functor.obj (hopfSpec (CommRingCat.of R)) (op (CommHopfAlgCat.of R H)))

/-- The affine scheme `X = Spec A` over `Spec R`. -/
local notation "𝐗[" R ", " A "]" =>
  Functor.obj (algSpec (CommRingCat.of R)) (op (CommAlgCat.of R A))

attribute [local instance] specModObj

section Field

variable {k H A : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing A] [Algebra k A] [ComoduleAlgebra k H A]

/-- The image in the affine quotient of the rational point of `q` is the point of the restriction of
`q` to the coinvariants. -/
-- This is not a `simp` lemma: `simp` first rewrites its left side with `AlgHom.toSection_left`.
theorem _root_.AlgHom.projection_toSection_left_apply (q : A →ₐ[k] k)
    (a : (𝟙_ (Over (Spec (CommRingCat.of k)))).left) :
    AffineQuotient.projection k H A (q.toSection.left a) =
      Spec.map (CommRingCat.ofHom (q.comp (coinvariants k H A).val : _ →+* k)) a := by
  rw [AlgHom.comp_toRingHom, CommRingCat.ofHom_comp, Spec.map_comp, Scheme.Hom.comp_apply,
    AlgHom.toSection_left, AffineQuotient.projection_def]
  -- The algebra map from the coinvariants to `A` is the inclusion by definition.
  rfl

/-- Two rational points have the same image in the affine quotient exactly when they agree on the
coinvariants. -/
theorem _root_.AlgHom.projection_toSection_left_apply_eq_iff (q r : A →ₐ[k] k)
    (a : (𝟙_ (Over (Spec (CommRingCat.of k)))).left) :
    AffineQuotient.projection k H A (q.toSection.left a) =
        AffineQuotient.projection k H A (r.toSection.left a) ↔
      q.comp (coinvariants k H A).val = r.comp (coinvariants k H A).val := by
  rw [AlgHom.projection_toSection_left_apply,
    AlgHom.projection_toSection_left_apply]
  exact AlgHom.specMap_apply_inj a

variable [IsAlgClosed k] [Algebra.FiniteType k H]

/-- **Closed orbits above a character.** Let a linearly reductive group `Spec H` of finite type over
an algebraically closed field act on `Spec A` of finite type. Each homomorphism from the algebra of
coinvariants of `A` to `k` extends to a homomorphism `A → k` with closed orbit. -/
theorem exists_hasClosedOrbit_comp_val_eq [Algebra.FiniteType k A]
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H) (ψ : coinvariants k H A →ₐ[k] k) :
    ∃ q : A →ₐ[k] k, HasClosedOrbit H q ∧ q.comp (coinvariants k H A).val = ψ := by
  let a : Spec (CommRingCat.of k) := IsLocalRing.closedPoint k
  let p : AffineQuotient.quotient k H A := Spec.map (CommRingCat.ofHom (ψ : _ →+* k)) a
  have hs : Spec.map (CommRingCat.ofHom (ψ : _ →+* k)) ≫ 𝐗[k, coinvariants k H A].hom = 𝟙 _ := by
    rw [← AlgHom.toSection_left]
    exact Over.w ψ.toSection
  have hp : IsClosed {p} := isClosed_singleton_of_section hs
  obtain ⟨_, ⟨hc, hsub, x, rfl⟩, -⟩ :=
    AffineQuotient.existsUnique_isClosed_orbit_subset_preimage_projection_of_isLinearlyReductive
      hH hp
  obtain ⟨q, rfl⟩ := AlgHom.toSection_bijective.2 x
  refine ⟨q, hasClosedOrbit_iff.2 hc, (AlgHom.specMap_apply_inj a).1 ?_⟩
  exact (AlgHom.projection_toSection_left_apply (H := H) q a).symm.trans
    (hsub (SchemeAction.left_apply_mem_orbit 𝐆[k, H] _ _))

/-- **Uniqueness of the closed orbit above a character.** Under the action of a linearly reductive
group of finite type over an algebraically closed field on `Spec A`, two rational points with closed
orbits that agree on the coinvariants are translates of each other. -/
theorem HasClosedOrbit.exists_pointAct_eq (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H)
    {q r : A →ₐ[k] k} (hq : HasClosedOrbit H q) (hr : HasClosedOrbit H r)
    (h : q.comp (coinvariants k H A).val = r.comp (coinvariants k H A).val) :
    ∃ g : WithConv (H →ₐ[k] k), q.pointAct g = r := by
  let a : (𝟙_ (Over (Spec (CommRingCat.of k)))).left := IsLocalRing.closedPoint k
  have hO :=
    AffineQuotient.orbit_eq_orbit_of_isLinearlyReductive_of_isClosed_of_projection_eq
      hH (hasClosedOrbit_iff.1 hq)
      (hasClosedOrbit_iff.1 hr) a
      ((AlgHom.projection_toSection_left_apply_eq_iff q r a).2 h)
  obtain ⟨y, hy⟩ := (SchemeAction.left_apply_mem_orbit_iff 𝐆[k, H] _ _ a).1
    (hO ▸ SchemeAction.left_apply_mem_orbit 𝐆[k, H] r.toSection a)
  -- The underlying scheme of `𝐆[k, H]` is `𝐗[k, H]` by definition, so `y` is a section.
  obtain ⟨g, rfl⟩ := AlgHom.toSection_bijective (R := k) (A := H).2 y
  exact ⟨(toConv g)⁻¹, AlgHom.toSection_bijective.1
    ((WithConv.toSection_smul_toSection (toConv g) q).symm.trans hy)⟩

end Field

section Family

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {I : Type v} [Nonempty I] {A : I → Type u} [∀ i, CommRing (A i)]
  [∀ i, Algebra k (A i)] [∀ i, ComoduleAlgebra k H (A i)] [∀ i, Algebra.FiniteType k (A i)]

/-- **An extremal character.** Let a linearly reductive group `Spec H` of finite type over an
algebraically closed field act on a nonempty family of schemes `Spec (A i)` of finite type, and let
`ψ i` be a character of the coinvariants of `A i`. There are a member `i` and a rational point `q`
with closed orbit above `ψ i` with the following property. Let `f : A i → A j` be equivariant and
compatible with `ψ i` and `ψ j`. Then exactly one rational point with closed orbit above `ψ j`
restricts to `q` along `f`, and each rational point of `Spec H` that fixes `q` fixes this point. -/
theorem exists_forall_existsUnique_hasClosedOrbit_comp_eq
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H)
    (ψ : ∀ i, coinvariants k H (A i) →ₐ[k] k) :
    ∃ (i : I) (q : A i →ₐ[k] k), HasClosedOrbit H q ∧ q.comp (coinvariants k H (A i)).val = ψ i ∧
      ∀ (j : I) (f : A i →ₐ[k] A j) (hf : ∀ a, Comodule.coact (R := k) (C := H) (f a) =
          Algebra.TensorProduct.map f (AlgHom.id k H) (Comodule.coact (R := k) (C := H) a)),
        (ψ j).comp (coinvariantsMap f hf) = ψ i →
          (∃! r : A j →ₐ[k] k, (HasClosedOrbit H r ∧ r.comp (coinvariants k H (A j)).val = ψ j) ∧
              r.comp f = q) ∧
            ∀ r : A j →ₐ[k] k, HasClosedOrbit H r → r.comp (coinvariants k H (A j)).val = ψ j →
              r.comp f = q → ∀ g : WithConv (H →ₐ[k] k), q.pointAct g = q → r.pointAct g = r := by
  choose q hq hqψ using fun i ↦ exists_hasClosedOrbit_comp_val_eq (A := A i) hH (ψ i)
  let a : (𝟙_ (Over (Spec (CommRingCat.of k)))).left := IsLocalRing.closedPoint k
  obtain ⟨i, hi⟩ := SchemeAction.exists_forall_existsUnique_comp_eq 𝐆[k, H]
    (fun i ↦ 𝐗[k, A i]) fun i ↦ (q i).toSection
  refine ⟨i, q i, hq i, hqψ i, fun j f hf hψ ↦ ?_⟩
  have : IsModHom 𝐆[k, H] ((algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom f).op) :=
    specModObj_isModHom f (AlgHom.ext fun b ↦ by simpa using hf b)
  -- The closed orbit of `q i` lies in the closure of the orbit of the restriction of `q j`.
  have hmem : (q i).toSection.left a ∈ SchemeAction.orbitClosure 𝐆[k, H]
      ((q j).toSection ≫ (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom f).op) := by
    rw [← AlgHom.toSection_comp]
    refine
      AffineQuotient.orbit_subset_orbitClosure_of_isLinearlyReductive_of_isClosed_of_projection_eq
        hH (hasClosedOrbit_iff.1 (hq i))
        a ((AlgHom.projection_toSection_left_apply_eq_iff _ _ a).2 ?_)
        (SchemeAction.left_apply_mem_orbit 𝐆[k, H] _ a)
    rw [hqψ, ← hψ, ← hqψ j]
    exact AlgHom.ext fun _ ↦ by simp
  obtain ⟨⟨w, ⟨hw, g₀, hg₀⟩, huniq⟩, hstab⟩ := hi j _ a hmem
  -- The points with closed orbit above `ψ j` are the translates of `q j`.
  have htrans (r : A j →ₐ[k] k) (hr : HasClosedOrbit H r)
      (hrψ : r.comp (coinvariants k H (A j)).val = ψ j) :
      ∃ g : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ 𝐆[k, H],
        g • (q j).toSection = r.toSection := by
    obtain ⟨g, rfl⟩ := (hq j).exists_pointAct_eq hH hr ((hqψ j).trans hrψ.symm)
    exact ⟨_, (WithConv.toSection_smul_toSection g⁻¹ (q j)).trans (by rw [inv_inv])⟩
  refine ⟨?_, fun r hr hrψ hrf g hg ↦ ?_⟩
  · obtain ⟨r, rfl⟩ := AlgHom.toSection_bijective.2 w
    refine ⟨r, ⟨⟨?_, ?_⟩, ?_⟩, fun r' ⟨⟨hr', hrψ'⟩, hrf'⟩ ↦ ?_⟩
    · rw [hasClosedOrbit_iff, ← hg₀, SchemeAction.orbit_smul]
      exact hasClosedOrbit_iff.1 (hq j)
    · rw [← hqψ j, ← AlgHom.projection_toSection_left_apply_eq_iff _ _ a, ← hg₀]
      exact AffineQuotient.projection_smul_left_apply _ _ _
    · exact AlgHom.toSection_bijective.1 ((AlgHom.toSection_comp r f).trans hw)
    · exact AlgHom.toSection_bijective.1 (huniq _
        ⟨(AlgHom.toSection_comp r' f).symm.trans (by rw [hrf']), htrans r' hr' hrψ'⟩)
  · obtain ⟨g', hg'⟩ := htrans r hr hrψ
    -- The underlying scheme of `𝐆[k, H]` is `𝐗[k, H]` by definition, so this section
    -- is a point of the group scheme.
    have h := hstab g' (by rw [hg', ← AlgHom.toSection_comp, hrf]) (g⁻¹.ofConv.toSection)
      ((WithConv.toSection_smul_toSection g⁻¹ (q i)).trans (by rw [inv_inv, hg]))
    rw [hg'] at h
    exact AlgHom.toSection_bijective.1
      (((WithConv.toSection_smul_toSection g⁻¹ r).trans (by rw [inv_inv])).symm.trans h)

end Family

end TauCeti.ComoduleAlgebra
