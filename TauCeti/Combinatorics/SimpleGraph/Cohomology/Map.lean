/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Cohomology.Holonomy

/-!
# Changing the coefficients of the first cohomology of a graph

A homomorphism of coefficient groups `A →* B` sends the `1`-cochains of a simple graph to the
`1`-cochains and, since the coboundary of a vertex function `φ : V → A` is carried to the
coboundary of `f ∘ φ`, the first cohomology `H¹(G, A)` to `H¹(G, B)`. This is the map through
which a change of coefficient group acts on the first cohomology, and it is the map induced on
`H¹(G, kˣ)` by a monoid homomorphism `k → l`, the two coefficient groups being the units of the
coefficient rings and the parameters being recorded by unit-valued ratios.

The map on cohomology is injective as soon as the homomorphism of coefficient groups is. The
injectivity is the statement that a cochain whose image is a coboundary is itself a coboundary, and
this is a statement about holonomy: the image of the holonomy of a cochain along a closed walk is
the holonomy of its image, which is trivial for a coboundary, and injectivity then makes the
holonomy of the cochain along every closed walk trivial.

No surjectivity statement is developed in this file: the classification results which follow from
the injectivity below are the reason the map is introduced.

## Main definitions

* `SimpleGraph.oneCochainsMap`: the homomorphism of `1`-cochains induced by a homomorphism of
  coefficient groups.
* `SimpleGraph.firstCohomologyMap`: the induced homomorphism `H¹(G, A) → H¹(G, B)`.

## Main results

* `SimpleGraph.oneCochainsMap_apply`: the image cochain takes values in the image of the
  homomorphism.
* `SimpleGraph.oneCochainsMap_coboundary`: a coboundary is sent to the coboundary of the composed
  vertex function.
* `SimpleGraph.Walk.holonomy_oneCochainsMap`: the holonomy of an image cochain is the image of the
  holonomy.
* `SimpleGraph.oneCochainsMap_injective`: an injective homomorphism of coefficient groups induces
  an injective map on `1`-cochains.
* `SimpleGraph.oneCochainsMap_id`, `SimpleGraph.oneCochainsMap_comp`: mapping cochains is
  functorial in the homomorphism of coefficient groups.
* `SimpleGraph.firstCohomologyMap_mk`: the induced map sends the class of a cochain to the class of
  its image.
* `SimpleGraph.firstCohomologyMap_id`, `SimpleGraph.firstCohomologyMap_comp`: mapping cohomology
  classes is functorial in the homomorphism of coefficient groups.
* `SimpleGraph.firstCohomologyMap_mk_eq_one_iff`: a cochain is a coboundary exactly when its image
  is a coboundary, for an injective homomorphism of coefficient groups.
* `SimpleGraph.firstCohomologyMap_injective`: **an injective homomorphism of coefficient groups
  induces an injective map on the first cohomology**.

## References

The first cohomology of a graph with coefficients in the units of a field is the group in which
C. Couture, *Skew-Zigzag Algebras*, Section 4, https://arxiv.org/abs/1509.08405, classifies
skew-zigzag parameters. The map above is the change of coefficients along a homomorphism of
coefficient groups: the map induced on the first cohomology by that homomorphism, which carries
the class of a parameter of coefficients `k` to the class of its image of coefficients `l`.
-/

public section

namespace SimpleGraph

universe u v z t

variable {V : Type u} (G : SimpleGraph V)

/-- The homomorphism of `1`-cochains induced by a homomorphism of coefficient groups. -/
def oneCochainsMap {A : Type v} {B : Type z} [CommGroup A] [CommGroup B] (f : A →* B) :
    G.oneCochains A →* G.oneCochains B where
  toFun σ := ⟨fun d ↦ f ((σ : G.Dart → A) d), by
    rw [mem_oneCochains_iff]
    intro d
    simp only [oneCochains_apply_symm, map_inv]⟩
  map_one' := by
    ext d
    simp
  map_mul' σ τ := by
    ext d
    simp

variable {A : Type v} {B : Type z} [CommGroup A] [CommGroup B]

/-- The value of an image cochain on a dart is the image of the value of the cochain. -/
@[simp]
theorem oneCochainsMap_apply (f : A →* B) (σ : G.oneCochains A) (d : G.Dart) :
    (G.oneCochainsMap f σ : G.Dart → B) d = f ((σ : G.Dart → A) d) := (rfl)

/-- **A coboundary is carried to the coboundary of the composed vertex function.** -/
@[simp]
theorem oneCochainsMap_coboundary (f : A →* B) (φ : V → A) :
    G.oneCochainsMap f (G.coboundary A φ) = G.coboundary B (f ∘ φ) := by
  ext d
  simp [oneCochainsMap_apply, coboundary_apply, Function.comp_def]

/-- An injective homomorphism of coefficient groups induces an injective map on `1`-cochains. -/
theorem oneCochainsMap_injective (f : A →* B) (hf : Function.Injective f) :
    Function.Injective (G.oneCochainsMap f) := by
  intro σ τ h
  have h' : ∀ d : G.Dart, f ((σ : G.Dart → A) d) = f ((τ : G.Dart → A) d) := by
    intro d
    have h'' := congrFun (congrArg Subtype.val h) d
    rwa [oneCochainsMap_apply, oneCochainsMap_apply] at h''
  exact Subtype.ext (funext fun d => hf (h' d))

/-- Mapping cochains along the identity homomorphism of coefficient groups changes nothing. -/
@[simp]
theorem oneCochainsMap_id :
    G.oneCochainsMap (MonoidHom.id A) = MonoidHom.id (G.oneCochains A) := by
  ext σ
  rfl

/-- Mapping cochains along a composite of homomorphisms of coefficient groups is their successive
mapping. -/
@[simp]
theorem oneCochainsMap_comp {C : Type t} [CommGroup C] (f : A →* B) (g : B →* C) :
    G.oneCochainsMap (g.comp f) = (G.oneCochainsMap g).comp (G.oneCochainsMap f) := by
  ext σ
  rfl

variable {G} in
/-- The holonomy of an image cochain is the image of the holonomy. -/
@[simp]
theorem Walk.holonomy_oneCochainsMap {u w : V} (p : G.Walk u w) (f : A →* B)
    (σ : G.oneCochains A) : p.holonomy (G.oneCochainsMap f σ) = f (p.holonomy σ) := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih]

/-- **A cochain whose image is a coboundary is a coboundary**, for an injective homomorphism of
coefficient groups: the holonomy of the image along a closed walk is trivial, hence so is the
holonomy of the cochain. -/
private theorem exists_coboundary_of_eq_coboundary_map (f : A →* B) (hf : Function.Injective f)
    {σ : G.oneCochains A} {ψ : V → B} (hψ : G.oneCochainsMap f σ = G.coboundary B ψ) :
    ∃ φ : V → A, G.coboundary A φ = σ := by
  refine FirstCohomology.mk_eq_one_iff.mp (FirstCohomology.mk_eq_one_iff_forall_holonomy.mpr
    fun u p ↦ hf ?_)
  rw [← Walk.holonomy_oneCochainsMap, hψ, Walk.holonomy_coboundary, div_self', map_one]

/-- **The map on the first cohomology induced by a homomorphism of coefficient groups.** -/
def firstCohomologyMap (f : A →* B) : G.FirstCohomology A →* G.FirstCohomology B :=
  FirstCohomology.lift ((FirstCohomology.mk G B).comp (G.oneCochainsMap f)) (by
    rintro _ ⟨φ, rfl⟩
    refine MonoidHom.mem_ker.mpr ?_
    rw [MonoidHom.comp_apply, oneCochainsMap_coboundary, FirstCohomology.mk_coboundary])

/-- The induced map sends the cohomology class of a cochain to that of its image. -/
@[simp]
theorem firstCohomologyMap_mk (f : A →* B) (σ : G.oneCochains A) :
    G.firstCohomologyMap f (FirstCohomology.mk G A σ) =
      FirstCohomology.mk G B (G.oneCochainsMap f σ) := by
  rw [firstCohomologyMap, FirstCohomology.lift_mk, MonoidHom.comp_apply]

/-- Mapping cohomology classes along the identity homomorphism of coefficient groups changes
nothing. -/
@[simp]
theorem firstCohomologyMap_id :
    G.firstCohomologyMap (MonoidHom.id A) = MonoidHom.id (G.FirstCohomology A) := by
  ext x
  obtain ⟨σ, rfl⟩ := FirstCohomology.mk_surjective x
  simp only [firstCohomologyMap_mk, oneCochainsMap_id, MonoidHom.id_apply]

/-- Mapping cohomology classes along a composite of homomorphisms of coefficient groups is their
successive mapping. -/
@[simp]
theorem firstCohomologyMap_comp {C : Type t} [CommGroup C] (f : A →* B) (g : B →* C) :
    G.firstCohomologyMap (g.comp f) = (G.firstCohomologyMap g).comp (G.firstCohomologyMap f) := by
  ext x
  obtain ⟨σ, rfl⟩ := FirstCohomology.mk_surjective x
  simp only [firstCohomologyMap_mk, oneCochainsMap_comp, MonoidHom.comp_apply]

/-- **A `1`-cochain is a coboundary exactly when its image is a coboundary**, for an injective
homomorphism of coefficient groups. -/
theorem firstCohomologyMap_mk_eq_one_iff (f : A →* B) (hf : Function.Injective f)
    (σ : G.oneCochains A) :
    G.firstCohomologyMap f (FirstCohomology.mk G A σ) = 1 ↔ ∃ φ : V → A,
      G.coboundary A φ = σ := by
  rw [firstCohomologyMap_mk, FirstCohomology.mk_eq_one_iff]
  constructor
  · rintro ⟨ψ, hψ⟩
    exact exists_coboundary_of_eq_coboundary_map G f hf hψ.symm
  · rintro ⟨φ, hφ, rfl⟩
    exact ⟨f ∘ φ, by rw [oneCochainsMap_coboundary]⟩

/-- **An injective homomorphism of coefficient groups induces an injective map on the first
cohomology.** -/
theorem firstCohomologyMap_injective (f : A →* B) (hf : Function.Injective f) :
    Function.Injective (G.firstCohomologyMap f) := by
  rw [injective_iff_map_eq_one]
  rintro x hx
  obtain ⟨σ, rfl⟩ := FirstCohomology.mk_surjective x
  rw [firstCohomologyMap_mk_eq_one_iff G f hf] at hx
  exact FirstCohomology.mk_eq_one_iff.mpr hx

end SimpleGraph
