/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Galois.Decomposition
public import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
public import TauCeti.CategoryTheory.Galois.Connected
public import TauCeti.CategoryTheory.Galois.Topology
import TauCeti.CategoryTheory.Galois.FiberFunctorIso
import TauCeti.GroupTheory.GroupAction.Stabilizer.Supplement

/-!
# Surjectivity, injectivity and image of homomorphisms of fundamental groups

Let `C` and `D` be Galois categories, `F : C ⥤ FintypeCat` a fibre functor and `P : D ⥤ C` a
functor such that `P ⋙ F` is again a fibre functor. Precomposition with `P` induces a continuous
homomorphism of fundamental groups `Aut F →* Aut (P ⋙ F)`
(`CategoryTheory.PreGaloisCategory.continuous_mapAut_whiskeringLeft`). This is how a morphism of
schemes `T ⟶ S` acts on étale fundamental groups, with `P` the base change of finite étale covers
along it.

This file characterises surjectivity and injectivity of this homomorphism, and its image, in terms
of `P`:

* it is surjective if and only if `P` carries connected objects to connected objects;
* it is injective if and only if every connected object `A` of `C` is a quotient of a subobject of
  `P.obj Y` for some `Y`, that is, there are a monomorphism `Z ⟶ P.obj Y` and an epimorphism
  `Z ⟶ A`;
* an automorphism of `P ⋙ F` lies in its image if and only if, for every `Y`, it carries the
  fibre of each connected subobject of `P.obj Y` into itself.

Surjectivity uses Mathlib's criterion `toAut_surjective_of_isPretransitive`: a compact group
acting naturally and continuously on the fibres of `P ⋙ F`, transitively on those of Galois
objects, surjects onto `Aut (P ⋙ F)`. Here `Aut F` acts on `(P ⋙ F).obj Y = F.obj (P.obj Y)`,
transitively when `P.obj Y` is connected. Conversely, if `Aut F` acts transitively on the
nonempty fibre of an object, the object is connected
(`CategoryTheory.PreGaloisCategory.FiberFunctor.isConnected_of_isPretransitive`).

For injectivity, a kernel element acts trivially on every fibre of `P ⋙ F`, hence on the fibres of
subobjects and quotients of objects `P.obj Y`, hence on all fibres if these exhaust the connected
objects. Conversely, if the homomorphism is injective, it is a closed embedding because `Aut F`
is compact, so the stabiliser of a point `a` of the fibre of `A` contains the preimage of the
stabiliser of a point `y` of the fibre of some `P.obj Y`. The connected component of
`P.obj Y ⨯ A` through `(y, a)` then maps monomorphically to `P.obj Y` and epimorphically to `A`.

For the image, the image of the compact group `Aut F` is compact, hence closed. An automorphism
`τ` outside it therefore has a neighbourhood `τ • V` disjoint from it, where `V` is the stabiliser
of a point `y` of the fibre of some `P.obj Y`, since these stabilisers form a neighbourhood basis
of the identity. If `τ` preserves the fibre of the connected component `Z` of `P.obj Y` through
`y`, then some `σ` in `Aut F`, acting transitively on that fibre, moves `y` to `τ • y`, so the
image of `σ` lies in `τ • V`, a contradiction.

The same stabilisers give the following complement: for an open subgroup `U` of `Aut F` there is one
connected object `Y` such that every subgroup of `Aut F` acting transitively on the fibre of `Y`
generates `Aut F` together with `U`. So if the image of a homomorphism to `Aut F` acts transitively
on the fibre of `Y`, that image and `U` together generate `Aut F`.

## Main results

* `CategoryTheory.PreGaloisCategory.FiberFunctor.eq_one_of_forall_exists`: an automorphism of a
  fibre functor is the identity if every connected object is a quotient of a subobject of an object
  on whose fibre it acts trivially.
* `CategoryTheory.PreGaloisCategory.exists_isConnected_forall_codisjoint`: a connected object `Y`
  such that every subgroup of `Aut F` transitive on the fibre of `Y` generates `Aut F` together with
  a given open subgroup.
* `CategoryTheory.PreGaloisCategory.mapAut_whiskeringLeft_surjective_iff`: the homomorphism
  `Aut F →* Aut (P ⋙ F)` is surjective if and only if `P` preserves connectedness.
* `CategoryTheory.PreGaloisCategory.mapAut_whiskeringLeft_injective_iff`: the homomorphism
  `Aut F →* Aut (P ⋙ F)` is injective if and only if every connected object of `C` is a quotient
  of a subobject of an object in the image of `P`.
* `CategoryTheory.PreGaloisCategory.mem_range_mapAut_whiskeringLeft_iff`: the image of
  `Aut F →* Aut (P ⋙ F)` consists of the automorphisms preserving the fibres of the connected
  subobjects of the objects in the image of `P`.

## References

* A. Grothendieck, *SGA 1*, Exposé V, Propositions 6.9 and 6.11.
* The Stacks Project, Lemma 0BN6 (Section 58.4, *Functors and homomorphisms*).
-/

public section

universe u₁ u₂ u₃ u₄ w

namespace CategoryTheory

namespace PreGaloisCategory

open Limits

variable {C : Type u₁} [Category.{u₂} C] {D : Type u₃} [Category.{u₄} D]

/-- An automorphism `σ` of a fibre functor is the identity if every connected object is a quotient
of a subobject of an object on whose fibre `σ` acts trivially. -/
theorem FiberFunctor.eq_one_of_forall_exists [PreGaloisCategory C] (F : C ⥤ FintypeCat.{w})
    [FiberFunctor F] {σ : Aut F} (h : ∀ (A : C) [IsConnected A], ∃ (X Z : C) (i : Z ⟶ X)
      (p : Z ⟶ A), Mono i ∧ Epi p ∧ ∀ x : F.obj X, σ • x = x) : σ = 1 := by
  have := FiberFunctor.galoisCategory F
  refine IsFundamentalGroup.non_trivial F σ fun Y y ↦ ?_
  obtain ⟨A, j, a, rfl, _, _⟩ := fiber_in_connected_component F Y y
  obtain ⟨X, Z, i, p, _, _, hX⟩ := h A
  obtain ⟨z, rfl⟩ := surjective_on_fiber_of_epi F p a
  have hz : σ • z = z := ConcreteCategory.injective_of_mono_of_preservesPullback (F.map i)
    (by rw [← mulAction_naturality, hX])
  rw [mulAction_naturality, mulAction_naturality, hz]

variable [GaloisCategory C] [GaloisCategory D] (P : D ⥤ C) (F : C ⥤ FintypeCat.{w})
  [FiberFunctor F]

/-- **Surjectivity criterion.** If `P ⋙ F` is a fibre functor, the homomorphism of fundamental
groups `Aut F →* Aut (P ⋙ F)` induced by `P` is surjective if and only if `P` carries connected
objects to connected objects. -/
theorem mapAut_whiskeringLeft_surjective_iff [FiberFunctor (P ⋙ F)] :
    Function.Surjective (((Functor.whiskeringLeft D C FintypeCat.{w}).obj P).mapAut F) ↔
      PreservesIsConnected P := by
  refine ⟨fun h ↦ ⟨fun {Y} _ ↦ ?_⟩, fun _ ↦ ?_⟩
  · -- `Aut F` acts on the nonempty fibre of `P.obj Y` through `Aut (P ⋙ F)`, transitively.
    have : Nonempty (F.obj (P.obj Y)) := nonempty_fiber_of_isConnected (P ⋙ F) Y
    have : MulAction.IsPretransitive (Aut F) (F.obj (P.obj Y)) := ⟨fun x x' ↦ by
      obtain ⟨τ, hτ⟩ := (FiberFunctor.isPretransitive_of_isConnected (P ⋙ F) Y).exists_smul_eq x x'
      obtain ⟨σ, rfl⟩ := h τ
      exact ⟨σ, hτ⟩⟩
    exact FiberFunctor.isConnected_of_isPretransitive F (P.obj Y)
  · -- `Aut F` acts on the fibres of `P ⋙ F` as on those of `F`; its image is all of
    -- `Aut (P ⋙ F)` by Mathlib's criterion for compact groups acting transitively.
    let (Y : D) : MulAction (Aut F) ((P ⋙ F).obj Y) :=
      inferInstanceAs (MulAction (Aut F) (F.obj (P.obj Y)))
    have : IsNaturalSMul (P ⋙ F) (Aut F) :=
      ⟨fun σ _ _ f x ↦ (mulAction_naturality F σ (P.map f) x).symm⟩
    have (Y : D) : ContinuousSMul (Aut F) ((P ⋙ F).obj Y) := continuousSMul_aut_fiber F (P.obj Y)
    have hsurj := toAut_surjective_of_isPretransitive (P ⋙ F) (Aut F) fun Y _ ↦
      have : IsConnected (P.obj Y) := PreservesIsConnected.preserves
      FiberFunctor.isPretransitive_of_isConnected F (P.obj Y)
    -- Both send `σ` to the automorphism acting on `(P ⋙ F).obj Y = F.obj (P.obj Y)` by `σ`;
    -- the local action instance above is this action by definition.
    have heq : toAut (P ⋙ F) (Aut F) =
        ((Functor.whiskeringLeft D C FintypeCat.{w}).obj P).mapAut F := by
      ext σ Y x
      rfl
    rwa [← heq]

/-- If `Aut F →* Aut (P ⋙ F)` is injective, every connected object `A` of `C` receives an
epimorphism from a subobject of some `P.obj Y`. -/
private theorem exists_mono_epi_of_mapAut_whiskeringLeft_injective [FiberFunctor (P ⋙ F)]
    (h : Function.Injective (((Functor.whiskeringLeft D C FintypeCat.{w}).obj P).mapAut F))
    (A : C) [IsConnected A] :
    ∃ (Y : D) (Z : C) (i : Z ⟶ P.obj Y) (p : Z ⟶ A), Mono i ∧ Epi p := by
  let φ : Aut F →* Aut (P ⋙ F) := ((Functor.whiskeringLeft D C FintypeCat.{w}).obj P).mapAut F
  obtain ⟨a⟩ := nonempty_fiber_of_isConnected F A
  -- `φ` is a closed embedding, so the stabiliser of `a` is the preimage of an open set `V`.
  obtain ⟨V, hV, hVa⟩ := ((continuous_mapAut_whiskeringLeft P F).isClosedEmbedding
    h).isInducing.isOpen_iff.mp (stabilizer_isOpen (Aut F) a)
  have hV1 : V ∈ nhds (1 : Aut (P ⋙ F)) := by
    refine hV.mem_nhds ?_
    have : (1 : Aut F) ∈ φ ⁻¹' V := hVa ▸ one_mem (MulAction.stabilizer (Aut F) a)
    rwa [Set.mem_preimage, map_one] at this
  -- `V` contains the stabiliser of a point `y` of the fibre of some `P.obj Y`.
  obtain ⟨⟨Y, y, _⟩, -, hY⟩ := (nhds_one_has_basis_stabilizers (P ⋙ F)).mem_iff.mp hV1
  -- Restating the type of `y` as the fibre of `F` at `P.obj Y`, which `(P ⋙ F).obj Y` is by
  -- definition, lets `Aut F` act on it; `φ σ` acts on `y` as `σ` does, by definition of `φ`.
  set y' : F.obj (P.obj Y) := y
  have hstab (σ : Aut F) (hσ : σ • y' = y') : σ • a = a := by
    have : σ ∈ φ ⁻¹' V := hY hσ
    rwa [hVa] at this
  -- The connected component `W` of `P.obj Y ⨯ A` through `(y, a)`.
  let e := fiberBinaryProductEquiv F (P.obj Y) A
  obtain ⟨W, j, w, hw, _, _⟩ := fiber_in_connected_component F (P.obj Y ⨯ A) (e.symm (y', a))
  have : Nonempty (F.obj W) := ⟨w⟩
  refine ⟨Y, W, j ≫ prod.fst, j ≫ prod.snd, ?_, epi_of_nonempty_of_isConnected F _⟩
  have he (u : F.obj (P.obj Y ⨯ A)) : e u = (F.map prod.fst u, F.map prod.snd u) := by
    obtain ⟨⟨p₁, p₂⟩, rfl⟩ := e.symm.surjective u
    simp [e]
  have hjinj : Function.Injective (F.map j) :=
    ConcreteCategory.injective_of_mono_of_preservesPullback (F.map j)
  -- The projection to `P.obj Y` is injective on the fibre of `W`: two points of it with the
  -- same first coordinate differ by some `σ`, which then fixes their second coordinate by
  -- `hstab`, after conjugating the first point back to the base point `w`.
  refine F.mono_of_mono_map ((ConcreteCategory.mono_iff_injective_of_preservesPullback _).mpr
    fun x₁ x₂ hx ↦ ?_)
  have : MulAction.IsPretransitive (Aut F) (F.obj W) :=
    FiberFunctor.isPretransitive_of_isConnected F W
  obtain ⟨τ, rfl⟩ := MulAction.exists_smul_eq (Aut F) w x₁
  obtain ⟨σ, rfl⟩ := MulAction.exists_smul_eq (Aut F) (τ • w) x₂
  have hwy : F.map (j ≫ prod.fst) w = y' := by simp [hw, e]
  have hwa : F.map (j ≫ prod.snd) w = a := by simp [hw, e]
  simp only [← mulAction_naturality, hwy] at hx
  have hσa : σ • τ • a = τ • a := by
    have := hstab (τ⁻¹ * σ * τ) (by rw [mul_smul, mul_smul, ← hx, inv_smul_smul])
    rwa [mul_smul, mul_smul, inv_smul_eq_iff] at this
  apply hjinj
  apply e.injective
  rw [he, he]
  simp only [← FintypeCat.comp_apply, ← F.map_comp, ← mulAction_naturality, hwy, hwa]
  exact Prod.ext hx hσa.symm

/-- **Injectivity criterion.** If `P ⋙ F` is a fibre functor, the homomorphism of fundamental
groups `Aut F →* Aut (P ⋙ F)` induced by `P` is injective if and only if every connected object
`A` of `C` is a quotient of a subobject of `P.obj Y` for some `Y`: there are a monomorphism
`i : Z ⟶ P.obj Y` and an epimorphism `p : Z ⟶ A`. -/
theorem mapAut_whiskeringLeft_injective_iff [FiberFunctor (P ⋙ F)] :
    Function.Injective (((Functor.whiskeringLeft D C FintypeCat.{w}).obj P).mapAut F) ↔
      ∀ (A : C) [IsConnected A], ∃ (Y : D) (Z : C) (i : Z ⟶ P.obj Y) (p : Z ⟶ A),
        Mono i ∧ Epi p := by
  refine ⟨fun h A _ ↦ exists_mono_epi_of_mapAut_whiskeringLeft_injective P F h A, fun h ↦ ?_⟩
  refine (injective_iff_map_eq_one _).mpr fun σ hσ ↦ FiberFunctor.eq_one_of_forall_exists F
    fun A _ ↦ ?_
  obtain ⟨Y, Z, i, p, hi, hp⟩ := h A
  -- The component of `φ σ = 1` at `Y` is the action of `σ` on the fibre of `P.obj Y`.
  exact ⟨P.obj Y, Z, i, p, hi, hp,
    fun y ↦ congr_arg (fun τ : Aut (P ⋙ F) ↦ τ.asIso.hom.app Y y) hσ⟩

/-- **Image criterion.** If `P ⋙ F` is a fibre functor, an automorphism `τ` of `P ⋙ F` lies in the
image of the homomorphism of fundamental groups `Aut F →* Aut (P ⋙ F)` induced by `P` if and only
if, for every object `Y` of `D`, it carries the fibre of each connected subobject of `P.obj Y` into
itself. -/
theorem mem_range_mapAut_whiskeringLeft_iff [FiberFunctor (P ⋙ F)] (τ : Aut (P ⋙ F)) :
    τ ∈ (((Functor.whiskeringLeft D C FintypeCat.{w}).obj P).mapAut F).range ↔
      ∀ (Y : D) (Z : C) [IsConnected Z] (i : Z ⟶ P.obj Y) [Mono i] (z : F.obj Z),
        ∃ z' : F.obj Z, τ.asIso.hom.app Y (F.map i z) = F.map i z' := by
  set φ : Aut F →* Aut (P ⋙ F) := ((Functor.whiskeringLeft D C FintypeCat.{w}).obj P).mapAut F
  refine ⟨?_, fun h ↦ by_contra fun hτ ↦ ?_⟩
  · rintro ⟨σ, rfl⟩ Y Z _ i _ z
    exact ⟨σ • z, mulAction_naturality F σ i z⟩
  -- The image is compact, hence closed, so `τ` has a neighbourhood `τ • stab(y)` avoiding it.
  have hcl : IsClosed (φ.range : Set (Aut (P ⋙ F))) := by
    rw [MonoidHom.coe_range]
    exact (isCompact_range (continuous_mapAut_whiskeringLeft P F)).isClosed
  have hV : (τ * ·) ⁻¹' (φ.range : Set (Aut (P ⋙ F)))ᶜ ∈ nhds (1 : Aut (P ⋙ F)) :=
    (hcl.isOpen_compl.preimage (continuous_const_mul τ)).mem_nhds (by simpa using hτ)
  obtain ⟨⟨Y, y, _⟩, -, hY⟩ := (nhds_one_has_basis_stabilizers (P ⋙ F)).mem_iff.mp hV
  -- Some `σ` acts on `y` as `τ` does, by transitivity on the connected component of `y`.
  obtain ⟨Z, i, z, hz, _, _⟩ := fiber_in_connected_component F (P.obj Y) y
  obtain ⟨z', hz'⟩ := h Y Z i z
  obtain ⟨σ, rfl⟩ := (FiberFunctor.isPretransitive_of_isConnected F Z).exists_smul_eq z z'
  have hσ : φ σ • y = τ • y := by
    rw [← hz]
    exact (mulAction_naturality F σ i z).trans hz'.symm
  exact hY (show τ⁻¹ * φ σ ∈ MulAction.stabilizer _ y by
    rw [MulAction.mem_stabilizer_iff, mul_smul, hσ, inv_smul_smul]) (by simp)

/-- **A connected object whose transitive subgroups generate modulo an open subgroup.** For an open
subgroup `U` of `Aut F` there is a connected object `Y` such that every subgroup `G` of `Aut F`
acting transitively on the fibre of `Y` satisfies `G ⊔ U = ⊤`. -/
theorem exists_isConnected_forall_codisjoint {U : Subgroup (Aut F)}
    (hU : IsOpen (U : Set (Aut F))) :
    ∃ Y : C, IsConnected Y ∧ ∀ G : Subgroup (Aut F), MulAction.IsPretransitive G (F.obj Y) →
      Codisjoint G U := by
  obtain ⟨⟨Y, y, _⟩, -, hY⟩ :=
    (nhds_one_has_basis_stabilizers F).mem_iff.mp (hU.mem_nhds U.one_mem)
  exact ⟨Y, inferInstance, fun G _ ↦ codisjoint_iff.mpr <|
    eq_top_mono (sup_le_sup_left (SetLike.coe_subset_coe.mp hY) G) (G.sup_stabilizer_eq_top y)⟩

end PreGaloisCategory

end CategoryTheory
