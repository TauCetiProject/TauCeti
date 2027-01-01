/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CrossedCocycle
public import TauCeti.Algebra.AlgebraicGroup.IdentityLocus
public import TauCeti.GroupTheory.CrossedCocycle.FreeGroup.Basic
import TauCeti.GroupTheory.CrossedCocycle.Inflation

/-!
# Crossed cocycles of a group with two generators and one relator

Let `G = Spec H` be an affine group over a commutative ring `k`, and let `Γ` be a group that acts on
`G` by automorphisms. Let `Γ` be presented by two generators and one relator `r`, by a surjection
`f` from the free group on `Bool` whose kernel is the normal closure of `r`. A crossed cocycle of
`Γ` is determined by its values at the generators, so the scheme of crossed cocycles is a closed
subscheme of `G × G`. It is the locus where one point of `G` over `G × G` is the identity: the value
at `r` of the crossed cocycle of the free group whose values at the generators are the two
projections. This file proves this for each algebra `A` that corepresents the crossed cocycles of
`Γ`.

The closed immersion is a presentation of `A` by the coordinate ring of `G × G`. If `G` is smooth,
it is a smooth presentation, so it computes the naive cotangent complex of `A`. The tame group of a
local field has two generators and one relator.

The general statement for a set of relators is
`TauCeti.crossedCocycleFunctor.corepresentableByRelatorQuotient`. There the algebra for the free
group is arbitrary, and here it is the tensor product `H ⊗[k] H`, whose differentials are known.

## Main definitions

* `TauCeti.CrossedCocycle.pairPoint`: the two components of a point of `G × G`.
* `TauCeti.CrossedCocycle.relatorPoint`: the value of a word at the universal pair of points.
* `TauCeti.CrossedCocycle.presentationHom`: the point of `G × G` of a crossed cocycle.

## Main results

* `TauCeti.CrossedCocycle.ker_presentationHom` and
  `TauCeti.CrossedCocycle.presentationHom_surjective`: the scheme of crossed cocycles is the locus
  in `G × G` where the relator has the value one.

## References

* J.-F. Dat, D. Helm, R. Kurinczuk and G. Moss, *Moduli of Langlands parameters*.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §VIII.1.
-/

public section

open CategoryTheory TensorProduct WithConv TauCeti.CommHopfAlgCat

noncomputable section

universe u v

namespace TauCeti.CrossedCocycle

section Points

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{v} k} {Γ : Type*} [Group Γ]
  {f : FreeGroup Bool →* Γ} {ρ : Γ →* Aut H} {B : Type*} [CommRing B] [Algebra k B]

/-- The components of a point of `G × G`: the first one at `false` and the second one at `true`. -/
def pairPoint (φ : H ⊗[k] H →ₐ[k] B) : Bool → WithConv (H →ₐ[k] B)
  | false => toConv (φ.comp Algebra.TensorProduct.includeLeft)
  | true => toConv (φ.comp Algebra.TensorProduct.includeRight)

@[simp]
theorem ofConv_pairPoint_false (φ : H ⊗[k] H →ₐ[k] B) :
    (pairPoint φ false).ofConv = φ.comp Algebra.TensorProduct.includeLeft :=
  (rfl)

@[simp]
theorem ofConv_pairPoint_true (φ : H ⊗[k] H →ₐ[k] B) :
    (pairPoint φ true).ofConv = φ.comp Algebra.TensorProduct.includeRight :=
  (rfl)

/-- A point of `G × G` is determined by its components. -/
theorem pairPoint_injective :
    Function.Injective (pairPoint : (H ⊗[k] H →ₐ[k] B) → Bool → WithConv (H →ₐ[k] B)) :=
  fun _ _ h ↦ Algebra.TensorProduct.ext (congrArg ofConv (congrFun h false))
    (congrArg ofConv (congrFun h true))

/-- Each pair of points of `G` is the pair of components of a point of `G × G`. -/
theorem pairPoint_surjective :
    Function.Surjective (pairPoint : (H ⊗[k] H →ₐ[k] B) → Bool → WithConv (H →ₐ[k] B)) :=
  fun x ↦ ⟨Algebra.TensorProduct.productMap (x false).ofConv (x true).ofConv, funext fun b ↦ by
    cases b <;> simp [pairPoint]⟩

/-- The components of a point are natural in the algebra of values. -/
theorem pairPoint_comp {C : Type*} [CommRing C] [Algebra k C] (g : B →ₐ[k] C)
    (φ : H ⊗[k] H →ₐ[k] B) (b : Bool) :
    pairPoint (g.comp φ) b = AlgHom.mapValue g (pairPoint φ b) := by
  cases b <;> ext <;> simp [pairPoint, AlgHom.mapValue_apply]

variable (f ρ) in
/-- The value of the word `r` at the universal pair of points: the value at `r` of the crossed
cocycle of the free group whose values at the generators are the two projections `G × G → G`. -/
def relatorPoint (r : FreeGroup Bool) : WithConv (H →ₐ[k] H ⊗[k] H) :=
  ofFreeGroup (α := (pointsAction ρ (H ⊗[k] H)).comp f) (pairPoint (.id k _)) r

/-- At a point `φ` of `G × G`, the value of the word `r` at the universal pair of points is the
value at `r` of the crossed cocycle of the free group whose values at the generators are the
components of `φ`. -/
theorem mapValue_relatorPoint {φ : H ⊗[k] H →ₐ[k] B}
    {c : CrossedCocycle ((pointsAction ρ B).comp f)} (hc : ∀ b, c (.of b) = pairPoint φ b)
    (r : FreeGroup Bool) : AlgHom.mapValue φ (relatorPoint f ρ r) = c r := by
  have h : (ofFreeGroup (α := (pointsAction ρ (H ⊗[k] H)).comp f) (pairPoint (.id k _))).map
      (AlgHom.mapValue φ) (α' := (pointsAction ρ B).comp f)
        (fun w x ↦ by simp only [MonoidHom.comp_apply, mapValue_pointsAction]) = c :=
    ext_freeGroup fun b ↦ by
      rw [map_apply, ofFreeGroup_of, hc, ← pairPoint_comp, AlgHom.comp_id]
  rw [← h, map_apply, relatorPoint]

variable (f) in
/-- The point of `G × G` whose components are the values of a crossed cocycle at the two
generators. -/
def presentationHom (c : CrossedCocycle (pointsAction ρ B)) : H ⊗[k] H →ₐ[k] B :=
  Algebra.TensorProduct.productMap (c (f (.of false))).ofConv (c (f (.of true))).ofConv

@[simp]
theorem pairPoint_presentationHom (c : CrossedCocycle (pointsAction ρ B)) (b : Bool) :
    pairPoint (presentationHom f c) b = c (f (.of b)) := by
  cases b <;> simp [pairPoint, presentationHom]

theorem presentationHom_eq_iff {c : CrossedCocycle (pointsAction ρ B)} {φ : H ⊗[k] H →ₐ[k] B} :
    presentationHom f c = φ ↔ ∀ b, c (f (.of b)) = pairPoint φ b := by
  rw [← pairPoint_injective.eq_iff, funext_iff]
  simp only [pairPoint_presentationHom]

/-- The point of `G × G` of a crossed cocycle is natural in the algebra of values. -/
theorem presentationHom_map {C : Type*} [CommRing C] [Algebra k C] (g : B →ₐ[k] C)
    (c : CrossedCocycle (pointsAction ρ B)) :
    presentationHom f (c.map _ (mapValue_pointsAction ρ g)) = g.comp (presentationHom f c) :=
  presentationHom_eq_iff.2 fun b ↦ by
    rw [pairPoint_comp, pairPoint_presentationHom, map_apply]

/-- The value of the word `r` at the pair of values of a crossed cocycle `c` of `Γ` is the value of
`c` at the image of `r`. -/
theorem mapValue_presentationHom_relatorPoint (c : CrossedCocycle (pointsAction ρ B))
    (r : FreeGroup Bool) : AlgHom.mapValue (presentationHom f c) (relatorPoint f ρ r) = c (f r) :=
  (mapValue_relatorPoint (c := c.comap f) (fun b ↦ by
    rw [comap_apply, pairPoint_presentationHom]) r).trans (comap_apply ..)

end Points

section Universal

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {Γ : Type*} [Group Γ]
  {f : FreeGroup Bool →* Γ} {ρ : Γ →* Aut H} (hf : Function.Surjective f) {r : FreeGroup Bool}
  (hr : f.ker = Subgroup.normalClosure {r})

include hf hr

/-- A point of `G × G` at which the relator has the value one is the pair of values of a crossed
cocycle of `Γ`. -/
theorem exists_presentationHom_eq {B : Type*} [CommRing B] [Algebra k B] (φ : H ⊗[k] H →ₐ[k] B)
    (hφ : (relatorPoint f ρ r).identityIdeal ≤ RingHom.ker (φ : H ⊗[k] H →+* B)) :
    ∃ d : CrossedCocycle (pointsAction ρ B), presentationHom f d = φ := by
  let d₀ : CrossedCocycle ((pointsAction ρ B).comp f) := ofFreeGroup (pairPoint φ)
  have hd₀ (b : Bool) : d₀ (.of b) = pairPoint φ b := ofFreeGroup_of _ b
  have h1 : d₀ r = 1 := by
    rw [← mapValue_relatorPoint hd₀, WithConv.identityIdeal_le_ker_iff.1 hφ]
  have hr1 : f r = 1 := MonoidHom.mem_ker.1 (hr ▸ Subgroup.subset_normalClosure rfl)
  obtain ⟨d, hd⟩ := (exists_comap_eq_iff hf (c := d₀)).2 <| by
    rw [hr, d₀.forall_mem_normalClosure_iff (by simp [hr1])]
    simpa using h1
  exact ⟨d, presentationHom_eq_iff.2 fun b ↦ by rw [← hd₀, ← hd, comap_apply]⟩

variable {A : CommAlgCat.{u} k} (e : (cocycleFunctor ρ).CorepresentableBy A)
  {c : CrossedCocycle (pointsAction ρ A)} (hc : e.homEquiv (𝟙 A) = c)

include e hc

/-- The universal property of `A` gives a map from `A` to the coordinate ring of the locus where the
relator has the value one. -/
private theorem exists_comp_presentationHom_eq :
    ∃ g : A →ₐ[k] H ⊗[k] H ⧸ (relatorPoint f ρ r).identityIdeal,
      g.comp (presentationHom f c) = Ideal.Quotient.mkₐ k _ := by
  obtain ⟨d, hd⟩ := exists_presentationHom_eq (ρ := ρ) hf hr
    (Ideal.Quotient.mkₐ k (relatorPoint f ρ r).identityIdeal) (Ideal.Quotient.mkₐ_ker k _).ge
  let g : A ⟶ .of k (H ⊗[k] H ⧸ (relatorPoint f ρ r).identityIdeal) := e.homEquiv.symm d
  have hg : c.map _ (mapValue_pointsAction ρ g.hom) = d :=
    (e.homEquiv_eq_map_of_homEquiv_id_eq hc g).symm.trans (e.homEquiv.apply_symm_apply _)
  exact ⟨g.hom, by rw [← hd, ← hg, presentationHom_map]⟩

/-- **The scheme of crossed cocycles is an identity locus.** Let `A` corepresent the crossed
cocycles of a group with two generators and one relator `r`. The kernel of the map from the
coordinate ring of `G × G` to `A` is the ideal of the locus where `r` has the value one. -/
theorem ker_presentationHom :
    RingHom.ker (presentationHom f c : H ⊗[k] H →+* A) = (relatorPoint f ρ r).identityIdeal := by
  have hr1 : f r = 1 := MonoidHom.mem_ker.1 (hr ▸ Subgroup.subset_normalClosure rfl)
  refine le_antisymm (fun x hx ↦ ?_) (WithConv.identityIdeal_le_ker_iff.2 (by
    rw [mapValue_presentationHom_relatorPoint, hr1, c.apply_one]))
  obtain ⟨g, hg⟩ := exists_comp_presentationHom_eq hf hr e hc
  have h := DFunLike.congr_fun hg x
  have hx' : presentationHom f c x = 0 := hx
  rw [AlgHom.comp_apply, hx', map_zero] at h
  exact Ideal.Quotient.eq_zero_iff_mem.1 h.symm

/-- The scheme of crossed cocycles of a group with two generators and one relator is a closed
subscheme of `G × G`. -/
theorem presentationHom_surjective : Function.Surjective (presentationHom f c) := fun a ↦ by
  obtain ⟨g, hg⟩ := exists_comp_presentationHom_eq hf hr e hc
  let s : H ⊗[k] H ⧸ (relatorPoint f ρ r).identityIdeal →ₐ[k] A :=
    Ideal.Quotient.liftₐ _ (presentationHom f c) fun _ hx ↦ (ker_presentationHom hf hr e hc).ge hx
  have hs : s.comp (Ideal.Quotient.mkₐ k _) = presentationHom f c :=
    Ideal.Quotient.liftₐ_comp ..
  have hsg : s.comp g = .id k A := by
    refine congrArg CommAlgCat.Hom.hom (e.homEquiv.injective (?_ :
      e.homEquiv (CommAlgCat.ofHom (s.comp g)) = e.homEquiv (𝟙 A)))
    rw [e.homEquiv_eq_map_of_homEquiv_id_eq hc, hc]
    refine comap_injective hf (ext_freeGroup fun b ↦ ?_)
    rw [comap_apply, comap_apply, ← pairPoint_presentationHom, presentationHom_map,
      CommAlgCat.hom_ofHom, AlgHom.comp_assoc, hg, hs, pairPoint_presentationHom]
  obtain ⟨x, hx⟩ := Ideal.Quotient.mkₐ_surjective k _ (g a)
  exact ⟨x, by rw [← hs, AlgHom.comp_apply, hx, ← AlgHom.comp_apply, hsg, AlgHom.id_apply]⟩

end Universal

end TauCeti.CrossedCocycle
