/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Tangent.Line
public import TauCeti.RingTheory.Finiteness.Nakayama.Sections

/-!
# Local equations of sections through a point of a kernel

Let `G` be a commutative group scheme over a domain `V` with an action `ρ` of `O`, `k` a field over
`V`, and `L` a tangent line of `G` over `Spec k` on which `O` acts through `χ` and into which `ρ b`
maps all tangent vectors. Let `Spec A ⟶ G` be the kernel of `ρ d`, for `d` coprime to `b` with
`χ d = 0`, and `A` of finite type over `V`. A point `ζ : A → B` of the kernel with values in a local
`k`-algebra `B`, with closed point `o = π ∘ ζ`, then has a parameter `t ∈ ker π` whose powers are
local equations for finitely many pairwise distinct sections `θ i : A → V` of the kernel: if `N` of
them pass through `o`, then `t ^ N` divides `ζ F` for every `F` vanishing along those through `o`,
and `ζ F ∣ t ^ N` for one `F` vanishing along all of them. The parameter is `t = o T - ζ T`, for a
function `T` with nonzero derivative along every nonzero tangent vector at `o`
(`TauCeti.GroupScheme.IsTangentLine.exists_forall_snd_eq_zero`), and the divisibilities are
`TauCeti.pow_card_dvd_of_sections` and `TauCeti.exists_dvd_pow_card_of_sections`.

In the intended application `G` is the abelian scheme of an object of a theta family over a
valuation subring of `ℂ`, `ρ` the action of `𝓞_E`, `d` a power of `β - b`, and the sections are the
torsion sections of a full level structure.

## Main results

* `TauCeti.GroupScheme.IsTangentLine.exists_pow_card_dvd`: the parameter `t` and its two
  divisibility properties.

## References

Adapted from `New.Variety.exists_isLocalEquation_pow_sectionCount` and
`New.Variety.vanishesAlong_of_map_pow_card_eq_zero` in
`src/Lib/Shimura/CongruenceRelation/KernelReduction.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0),
which state the result for torsion sections of theta objects and read the divisibilities as
vanishing of points of isogeny kernels; here the statement is about functions on any kernel of
finite type with a tangent line.
-/

public section

open CategoryTheory AlgebraicGeometry TrivSqZeroExt
open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.GroupScheme

variable {V : Type u} [CommRing V] {G : Over (Spec (.of V))} [GrpObj G] [IsCommMonObj G]
  {O : Type*} [Semiring O] {ρ : O →+* End (CommGrp.mk G)} {k : Type u} [Field k] [Algebra V k]

/-- **Local equations of sections of a kernel.** Let `V` be a domain, `k` a field over `V`, and `L`
a tangent line of `G` over `Spec k` on which `O` acts through `χ` and into which `ρ b` maps all
tangent vectors. Let `Spec A ⟶ G`, `A` of finite type over `V`, be the kernel of `ρ d`, for `d`
coprime to `b` with `χ d = 0`. Let `ζ : A → B` be a point with values in a local `k`-algebra `B`
with `k`-point `π`, and `o = π ∘ ζ`. Then some `t ∈ ker π` has the following property. For pairwise
distinct sections `θ i : A → V`, finitely many, of which `N` pass through `o`: `t ^ N` divides
`ζ F` for each `F` vanishing along the `θ i` through `o`, and some `F` vanishing along all `θ i`
has `ζ F ∣ t ^ N`. -/
theorem IsTangentLine.exists_pow_card_dvd [IsDomain V] {χ : O → k} {b : O} {L}
    (hL : IsTangentLine ρ (Spec.map (CommRingCat.ofHom (algebraMap V k))) χ b L) {d c r : O}
    (hd : χ d = 0) (hrc : r * d + c * b = 1) {A : Type u} [CommRing A] [Algebra V A]
    [Algebra.FiniteType V A]
    (j : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap V A))) ⟶ G) [Mono j]
    (hj : j ≫ (ρ d).asHom.hom.hom.hom = 1)
    (h_lift : ∀ ⦃T : Over (Spec (.of V))⦄ (w : T ⟶ G), w ≫ (ρ d).asHom.hom.hom.hom = 1 →
      ∃ u, u ≫ j = w)
    {B : Type*} [CommRing B] [IsLocalRing B] [Algebra V B] [Algebra k B] [IsScalarTower V k B]
    (ζ : A →ₐ[V] B) (π : B →ₐ[k] k) :
    ∃ t : B, π t = 0 ∧ ∀ {J : Type*} [Finite J] (θ : J → A →ₐ[V] V), θ.Injective →
      let N := Nat.card {i : J // (Algebra.ofId V k).comp (θ i) =
        (π.restrictScalars V).comp ζ}
      (∀ F : A, (∀ i, (Algebra.ofId V k).comp (θ i) = (π.restrictScalars V).comp ζ → θ i F = 0) →
        t ^ N ∣ ζ F) ∧ ∃ F : A, (∀ i, θ i F = 0) ∧ ζ F ∣ t ^ N := by
  set o : A →ₐ[V] k := (π.restrictScalars V).comp ζ
  obtain ⟨T, hT⟩ := hL.exists_forall_snd_eq_zero (B := .of k) hd hrc j hj h_lift
    (CommRingCat.ofHom (o : A →+* k)) (by
      rw [← Spec.map_comp]
      congr 1
      ext a
      exact o.commutes a)
  -- `T` detects the tangent vectors at `o`, read as `V`-algebra maps to `k[ε]`.
  replace hT (w : A →ₐ[V] DualNumber k) (hw : ∀ a : A, (w a).fst = o a) (hwT : (w T).snd = 0) :
      ∀ a : A, (w a).snd = 0 :=
    hT (CommRingCat.ofHom (w : A →+* DualNumber k)) (by
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1
      refine CommRingCat.hom_ext (RingHom.ext fun a ↦ ?_)
      simp [algebraMap_eq_inl']) hw hwT
  have hπ : IsLocalHom (π : B →+* k) :=
    .of_surjective (π : B →+* k) fun x ↦ ⟨algebraMap k B x, π.commutes x⟩
  have hζ_unit (a : A) (ha : o a ≠ 0) : IsUnit (ζ a) := hπ.map_nonunit (ζ a) ha.isUnit
  refine ⟨algebraMap k B (o T) - ζ T, by simp [o], fun {J} _ θ hθ ↦ ?_⟩
  -- Every section through `o` sends `θ i T - T` to `t`.
  have hθt (i : J) (hi : (Algebra.ofId V k).comp (θ i) = o) :
      (ζ : A →+* B) (algebraMap V A (θ i T) - T) = algebraMap k B (o T) - ζ T := by
    rw [map_sub, AlgHom.coe_toRingHom, AlgHom.commutes, ← hi, IsScalarTower.algebraMap_apply V k B,
      AlgHom.comp_apply, Algebra.ofId_apply]
  refine ⟨fun F hF ↦ ?_, ?_⟩
  · have := Fintype.ofFinite {i : J // (Algebra.ofId V k).comp (θ i) = o}
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    exact pow_card_dvd_of_sections hT (hθ.comp Subtype.val_injective) (fun i ↦ i.property)
      (χ := (ζ : A →+* B)) hζ_unit (fun i ↦ (hθt i.val i.property).symm.dvd) Finset.univ F
      fun i _ ↦ hF i.val i.property
  · exact exists_dvd_pow_card_of_sections θ (χ := (ζ : A →+* B)) hζ_unit
      fun i hi ↦ (hθt i hi).dvd

end TauCeti.GroupScheme
