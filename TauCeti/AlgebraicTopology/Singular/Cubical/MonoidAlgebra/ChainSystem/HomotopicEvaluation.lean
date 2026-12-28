/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.ChainSystem.Homotopy
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.ChainSystem.Map
import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.HomotopyInvariance
import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Homotopy

/-!
# Continuation cocycles of homotopic evaluation maps

A continuation chain system on spaces `N x y` and evaluation maps `r x y : N x y → G` into a
topological monoid, multiplicative for the composition maps, give a continuation cocycle over the
cubical chains of `G`. Two chain systems representing the same relative classes give cocycles
related by a parametrized cocycle
(`TauCeti.ContinuationChainSystem.IsRepresenting.nonempty_parametrizedCocycle`). This file lets the
evaluation maps change as well: if `r₀` and `r₁` are joined by a homotopy which is multiplicative at
every time, then the continuation cocycles of two representing chain systems, one evaluated by `r₀`
and the other by `r₁`, are related by a parametrized cocycle
(`TauCeti.ContinuationChainSystem.IsRepresenting.nonempty_parametrizedCocycle_of_homotopy`). The
continuation maps they induce are therefore chain homotopic
(`TauCeti.ParametrizedCocycle.homotopy`).

The proof applies the uniqueness of representing chain systems to the cylinders `I × N x y`, on
which the homotopy is one evaluation map: the two chain systems, put on the two ends of the
cylinder, represent the same classes there. The injectivity which uniqueness asks for passes from
`N x y` to its cylinder, by a general transfer along maps of pairs
(`TopPair.injective_homologyMap_cokernel_π_of_homotopy`).

## Main results

* `TopPair.injective_homologyMap_cokernel_π_of_homotopy`: the injectivity of `Hₙ(Y) → Hₙ(Y, B)`
  passes to `(X, A)` along a map of pairs whose map `X → Y` has a left inverse up to homotopy.
* `TauCeti.ContinuationChainSystem.IsRepresenting.nonempty_parametrizedCocycle_of_homotopy`: the
  continuation cocycles of two representing chain systems for homotopic evaluation maps are related
  by a parametrized cocycle.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 5 and 6.
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti
open scoped unitInterval

universe u

namespace TopPair

variable {k : Type u} [Ring k] {X Y : TopCat.{u}} {A : Set X} {B : Set Y}

/-- **Injectivity of the map to relative homology passes along maps of pairs.** Let `f : X → Y`
carry `A` into `B` and have a left inverse `g` up to homotopy, which need not respect the subspaces.
If `Hₙ(Y) → Hₙ(Y, B)` is injective on cubical homology, so is `Hₙ(X) → Hₙ(X, A)`. -/
theorem injective_homologyMap_cokernel_π_of_homotopy (f : X ⟶ Y) (hf : Set.MapsTo f A B)
    (g : Y ⟶ X) (H : TopCat.Homotopy (f ≫ g) (𝟙 X)) (n : ℕ)
    (hB : Function.Injective (HomologicalComplex.homologyMap
      (cokernel.π ((normalizedCubicalChainComplex k).map (ofSubset B).map)) n).hom) :
    Function.Injective (HomologicalComplex.homologyMap
      (cokernel.π ((normalizedCubicalChainComplex k).map (ofSubset A).map)) n).hom := by
  have hg := H.congr_homologyMap_normalizedCubicalChainComplex (k := k) n
  rw [Functor.map_comp, HomologicalComplex.homologyMap_comp, CategoryTheory.Functor.map_id,
    HomologicalComplex.homologyMap_id] at hg
  have h := congrArg (fun φ ↦ HomologicalComplex.homologyMap φ n)
    (π_cubicalChainComplexMap k (ofSubsetMap f hf))
  simp only [HomologicalComplex.homologyMap_comp, ofSubsetMap_fst] at h
  rw [← ModuleCat.mono_iff_injective] at hB ⊢
  have : Mono (HomologicalComplex.homologyMap ((normalizedCubicalChainComplex k).map f) n) :=
    mono_of_mono_fac hg
  exact mono_of_mono_fac h

end TopPair

namespace TauCeti

namespace ContinuationChainSystem

variable {P : Type*} [Fintype P] {ind : P → ℤ} {M : P → P → Type*}
  [∀ x y, TopologicalSpace (M x y)] {Q : Type*} [Fintype Q] {indQ : Q → ℤ} {M' : Q → Q → Type*}
  [∀ x y, TopologicalSpace (M' x y)] {N : P → Q → TopCat.{u}}
  {ι : ∀ x y z, C(M x y × M y z, M x z)} {ι' : ∀ x y z, C(M' x y × M' y z, M' x z)}
  {κ : ∀ x y z, C(M x y × N y z, N x z)} {κ' : ∀ x y z, C(N x y × M' y z, N x z)}
  {k : Type u} [CommRing k] {S : TwistingChainSystem ind ι k}
  {S' : TwistingChainSystem indQ ι' k} {T₀ T₁ : ContinuationChainSystem κ κ' S S'}
  {B : ∀ x y, Set (N x y)}
  {ν : ∀ x y, ((TopPair.ofSubset (B x y)).cubicalChainComplex k).homology (ind x - indQ y).toNat}
  {G : Type*} [Monoid G] [TopologicalSpace G] [ContinuousMul G] {q : ∀ x y, C(M x y, G)}
  {q' : ∀ x y, C(M' x y, G)} {r₀ r₁ : ∀ x y, C(N x y, G)}

/-! ### Continuation chain systems on cylinders -/

section Cylinder

/-- The inclusion of `N x y` at time `t` into its cylinder. -/
private abbrev cylinderAt (N : P → Q → TopCat.{u}) (t : I) (x : P) (y : Q) : C(N x y, I × N x y) :=
  ⟨fun v ↦ (t, v), by fun_prop⟩

/-- The composition map at the source of the cylinders, at a fixed time. -/
private abbrev cylinderSource (κ : ∀ x y z, C(M x y × N y z, N x z)) (x z : P) (y : Q) :
    C(M x z × (I × N z y), I × N x y) :=
  ⟨fun p ↦ (p.2.1, κ x z y (p.1, p.2.2)), by fun_prop⟩

/-- The composition map at the target of the cylinders, at a fixed time. -/
private abbrev cylinderTarget (κ' : ∀ x y z, C(N x y × M' y z, N x z)) (x : P) (z y : Q) :
    C((I × N x z) × M' z y, I × N x y) :=
  ⟨fun p ↦ (p.1.1, κ' x z y (p.1.2, p.2)), by fun_prop⟩

/-- A continuation chain system on the spaces `N x y`, put on their cylinders at time `t`. -/
private def cylinder (T : ContinuationChainSystem κ κ' S S') (t : I) :
    ContinuationChainSystem (N := fun x y ↦ TopCat.of (I × N x y)) (cylinderSource κ)
      (cylinderTarget κ') S S' :=
  (T.map (fun x y ↦ .id (M x y)) (fun x y ↦ .id (M' x y)) (cylinderAt N t) (fun _ _ _ _ _ ↦ rfl)
    (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)).copy S.map_id.symm
    S'.map_id.symm (fun x y ↦ cubicalChainSumMap k (cylinderAt N t x y) (T.chain x y))
    (funext₂ fun _ _ ↦ (map_chain ..).symm)

private theorem cylinder_chain (T : ContinuationChainSystem κ κ' S S') (t : I) (x : P) (y : Q) :
    (T.cylinder t).chain x y = cubicalChainSumMap k (cylinderAt N t x y) (T.chain x y) :=
  congrFun₂ (copy_chain ..) x y

omit [Fintype P] [Fintype Q] in
private theorem mapsTo_cylinderAt (B : ∀ x y, Set (N x y)) (t : I) (x : P) (y : Q) :
    Set.MapsTo (TopCat.ofHom (cylinderAt N t x y)) (B x y) (Prod.snd ⁻¹' B x y) :=
  fun _ hv ↦ hv

/-- A representing chain system, put on the cylinders at any time `t`, represents the images of its
classes under the inclusion at time `0`, since the inclusions at different times are homotopic. -/
private theorem IsRepresenting.cylinder {T : ContinuationChainSystem κ κ' S S'}
    (hT : T.IsRepresenting B ν) (t : I) :
    (T.cylinder t).IsRepresenting (N := fun x y ↦ TopCat.of (I × N x y))
      (fun x y ↦ Prod.snd ⁻¹' B x y) fun x y ↦
        (HomologicalComplex.homologyMap (TopPair.cubicalChainComplexMap k
          (TopPair.ofSubsetMap (TopCat.ofHom (cylinderAt N 0 x y)) (mapsTo_cylinderAt B 0 x y)))
            (ind x - indQ y).toNat).hom (ν x y) := by
  refine (isRepresenting_iff (N := fun x y ↦ TopCat.of (I × N x y)) _ _).2 fun x y hxy ↦ ?_
  let F : (cylinderAt N 0 x y).Homotopy (cylinderAt N t x y) :=
    { toFun := fun p ↦ (p.1 * t, p.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun p ↦ Prod.ext (zero_mul t) rfl
      map_one_left := fun p ↦ Prod.ext (one_mul t) rfl }
  have hF := (TopPair.ofSubsetHomotopy (g₀ := TopCat.ofHom (cylinderAt N 0 x y))
    (g₁ := TopCat.ofHom (cylinderAt N t x y)) (B := B x y)
      (B' := (Prod.snd : I × N x y → N x y) ⁻¹' B x y) F
      fun s _ hv ↦ mapsTo_cylinderAt B (s * t) x y hv).congr_homologyMap_cubicalChainComplexMap
        (k := k) (ind x - indQ y).toNat
  rw [hF, cylinder_chain]
  exact ((T.isRepresenting_iff ν).1 hT x y hxy).map _ (mapsTo_cylinderAt B t x y)

end Cylinder

/-! ### Homotopic evaluation maps -/

/-- **The continuation cocycles of two representing chain systems for homotopic evaluation maps are
related by a parametrized cocycle.** Let `T₀` and `T₁` represent the same classes `ν x y` of
`H_{ind x - indQ y}(N x y, B x y)`, under the hypotheses of
`TauCeti.ContinuationChainSystem.IsRepresenting.nonempty_parametrizedCocycle` on the composition
maps and the subspaces `B x y`. Let `r₀` and `r₁` be evaluation maps of the spaces `N x y` into a
topological monoid joined by homotopies `H x y` which are multiplicative for the composition maps at
every time. Then the continuation cocycle of `T₀` for `r₀` and that of `T₁` for `r₁` are joined by a
parametrized cocycle, so by `TauCeti.ParametrizedCocycle.homotopy` they induce chain homotopic
continuation maps. -/
theorem IsRepresenting.nonempty_parametrizedCocycle_of_homotopy (hT₀ : T₀.IsRepresenting B ν)
    (hT₁ : T₁.IsRepresenting B ν)
    (hκ : ∀ x w z y (a : M x w) (b : M w z) (c : N z y),
      κ x z y (ι x w z (a, b), c) = κ x w y (a, κ w z y (b, c)))
    (hκκ' : ∀ x w z y (a : M x w) (b : N w z) (c : M' z y),
      κ' x z y (κ x w z (a, b), c) = κ x w y (a, κ' w z y (b, c)))
    (hκ' : ∀ x w z y (a : N x w) (b : M' w z) (c : M' z y),
      κ' x z y (κ' x w z (a, b), c) = κ' x w y (a, ι' w z y (b, c)))
    (hB : ∀ x z y p, κ x z y p ∈ B x y) (hB' : ∀ x z y p, κ' x z y p ∈ B x y)
    (hinj : ∀ x y, indQ y ≤ ind x → Function.Injective (HomologicalComplex.homologyMap
      (cokernel.π ((normalizedCubicalChainComplex k).map (TopPair.ofSubset (B x y)).map))
        (ind x - indQ y).toNat).hom)
    (hq : ∀ x z y (u : M x z) (v : M z y), q x y (ι x z y (u, v)) = q x z u * q z y v)
    (hq' : ∀ x z y (u : M' x z) (v : M' z y), q' x y (ι' x z y (u, v)) = q' x z u * q' z y v)
    (hr₀κ : ∀ x z y (u : M x z) (v : N z y), r₀ x y (κ x z y (u, v)) = q x z u * r₀ z y v)
    (hr₀κ' : ∀ x z y (u : N x z) (v : M' z y), r₀ x y (κ' x z y (u, v)) = r₀ x z u * q' z y v)
    (hr₁κ : ∀ x z y (u : M x z) (v : N z y), r₁ x y (κ x z y (u, v)) = q x z u * r₁ z y v)
    (hr₁κ' : ∀ x z y (u : N x z) (v : M' z y), r₁ x y (κ' x z y (u, v)) = r₁ x z u * q' z y v)
    (H : ∀ x y, (r₀ x y).Homotopy (r₁ x y))
    (hHκ : ∀ x z y (t : I) (u : M x z) (v : N z y),
      H x y (t, κ x z y (u, v)) = q x z u * H z y (t, v))
    (hHκ' : ∀ x z y (t : I) (u : N x z) (v : M' z y),
      H x y (t, κ' x z y (u, v)) = H x z (t, u) * q' z y v) :
    Nonempty (ParametrizedCocycle (T₀.continuationCocycle r₀ hq hq' hr₀κ hr₀κ')
      (T₁.continuationCocycle r₁ hq hq' hr₁κ hr₁κ')) := by
  -- Put `T₀` and `T₁` on the ends of the cylinders `I × N x y`, which contract onto their ends.
  have hinj' (x : P) (y : Q) (hxy : indQ y ≤ ind x) :=
    TopPair.injective_homologyMap_cokernel_π_of_homotopy (k := k) (X := TopCat.of (I × N x y))
      (A := Prod.snd ⁻¹' B x y) (TopCat.ofHom ContinuousMap.snd) (fun _ hv ↦ hv)
      (TopCat.ofHom (cylinderAt N 0 x y))
      { toFun := fun p ↦ (p.1 * p.2.1, p.2.2)
        continuous_toFun := by fun_prop
        map_zero_left := fun p ↦ Prod.ext (zero_mul p.1) rfl
        map_one_left := fun p ↦ Prod.ext (one_mul p.1) rfl } _ (hinj x y hxy)
  obtain ⟨η⟩ := (hT₀.cylinder 0).nonempty_parametrizedCocycle (hT₁.cylinder 1)
    (fun x w z y a b c ↦ Prod.ext rfl (hκ x w z y a b c.2))
    (fun x w z y a b c ↦ Prod.ext rfl (hκκ' x w z y a b.2 c))
    (fun x w z y a b c ↦ Prod.ext rfl (hκ' x w z y a.2 b c))
    (fun x z y p ↦ hB x z y (p.1, p.2.2)) (fun x z y p ↦ hB' x z y (p.1.2, p.2)) hinj' hq hq'
    (r := fun x y ↦ (H x y).toContinuousMap) (fun x z y u v ↦ hHκ x z y v.1 u v.2)
    (fun x z y u v ↦ hHκ' x z y u.1 u.2 v)
  refine ⟨η.copy rfl rfl (fun x y ↦ ?_) fun x y ↦ ?_⟩
  · rw [continuationCocycle_ν, continuationCocycle_ν, cylinder_chain, ← LinearMap.comp_apply,
      ← cubicalChainSumMap_comp]
    exact congrArg (fun f ↦ cubicalChainSumMap k f _) (ContinuousMap.ext (H x y).apply_zero)
  · rw [continuationCocycle_ν, continuationCocycle_ν, cylinder_chain, ← LinearMap.comp_apply,
      ← cubicalChainSumMap_comp]
    exact congrArg (fun f ↦ cubicalChainSumMap k f _) (ContinuousMap.ext (H x y).apply_one)

end ContinuationChainSystem

end TauCeti
