/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.AlexanderSpanier.Suspension.Relative
public import TauCeti.Topology.Homotopy.Cube.Basic
public import TauCeti.Topology.Homotopy.FiberHomotopyEquiv.Basic
import TauCeti.Topology.Homotopy.FiberHomotopyEquiv.Pair
import TauCeti.Topology.Homotopy.HomotopyEquiv.Basic
import Mathlib.Data.Fintype.Option

/-!
# The cohomology of cube pairs

Let `Y` be a compact uniform space, for instance a compact metric space, and `N` a finite type with
`K` elements. Since `Y × [0, 1]^{Option N}` with its boundary is the relative cylinder over
`(Y × [0, 1]^N, Y × ∂[0, 1]^N)` (`TauCeti.AlexanderSpanier.relativeCylinderBoundary`),
induction on the number `K` of coordinates, using the relative suspension isomorphism
(`TauCeti.AlexanderSpanier.bijective_relativeCohomologyCup_relativeSuspension`) and the transport
of shifted cup modules along homotopy equivalences of pairs, here homeomorphisms
(`TauCeti.AlexanderSpanier.bijective_relativeCohomologyCup_homologyMap_of_homotopicWith`), gives
the **shifted cup module of the cube pair**: there is a class
`u ∈ H^K(Y × [0, 1]^N, Y × ∂[0, 1]^N; Λ)` such that

`Hʲ(Y; Λ) → H^{j+K}(Y × [0, 1]^N, Y × ∂[0, 1]^N; Λ)`, `v ↦ p^* v ⌣ u`,

is bijective in every degree `j`, for the projection `p` to `Y`
(`TauCeti.AlexanderSpanier.exists_bijective_relativeCohomologyCup_cubeBoundary`). For `N` with one
element this is the suspension isomorphism of the cylinder
(`TauCeti.AlexanderSpanier.bijective_relativeCohomologyCup_cylinderClass`), which needs no uniform
structure. For `Y` a circle, the cube pair is the model of the closing block of a chain of twist
maps and its exit set in the cup-length argument of Conley and Zehnder, where the class `u` shifts
the cohomology of the circle of diagonal roots into the relative cohomology of the block.

The class transports to every compact space `E` with a map `p : E → Y × [0, 1]^N` fibre homotopy
equivalent to the identity, relative to `L = p⁻¹(Y × ∂[0, 1]^N)`
(`TauCeti.AlexanderSpanier.exists_bijective_relativeCohomologyCup_preimage_cubeBoundary`): cup
product with the pulled-back class is bijective from `Hʲ(Y; Λ)` and from `Hʲ(E; Λ)` onto
`H^{j+K}(E, L; Λ)`. A fibre homotopy equivalence over `Y × [0, 1]^N` is a homotopy equivalence
of pairs relative to the preimages of `Y × ∂[0, 1]^N`, since its homotopies stay over the base.
Without the relative subspace, `E` simply has the cohomology of `Y`
(`TauCeti.AlexanderSpanier.bijective_cohomologyMap_fst_comp_of_fiberHomotopyEquiv`).

## Main results

* `TauCeti.AlexanderSpanier.bijective_cohomologyMap_fst_comp_of_homotopyEquiv`: a space homotopy
  equivalent to `Y × F`, for `F` contractible, has the cohomology of `Y`.
* `TauCeti.AlexanderSpanier.bijective_cohomologyMap_fst_comp_of_fiberHomotopyEquiv`: a space fibre
  homotopy equivalent to `Y × [0, 1]^N` has the cohomology of `Y`.
* `TauCeti.AlexanderSpanier.exists_bijective_relativeCohomologyCup_cubeBoundary`: the shifted cup
  module of the cube pair `(Y × [0, 1]^N, Y × ∂[0, 1]^N)`.
* `TauCeti.AlexanderSpanier.exists_bijective_relativeCohomologyCup_preimage_cubeBoundary`: the
  shifted cup module of a space fibre homotopy equivalent to `Y × [0, 1]^N`, relative to the
  preimage of `Y × ∂[0, 1]^N`.

## References

* E. H. Spanier, *Algebraic Topology*, McGraw–Hill, 1966, Chapter 6, Sections 6.4–6.6.
* C. Conley and E. Zehnder, *The Birkhoff–Lewis fixed point theorem and a conjecture of
  V. I. Arnold*, Invent. Math. 73 (1983), 33–49.
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex
open scoped unitInterval

universe w u u' v

namespace TauCeti.AlexanderSpanier

/-! ### Spaces homotopy equivalent to a product with a contractible space -/

section FiberHomotopyEquiv

variable {R : Type w} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]

variable (R M) in
/-- **A space homotopy equivalent to `Y × F`, for `F` contractible, has the cohomology of `Y`.**
Let `e : E ≃ₕ Y × F` be a homotopy equivalence of compact spaces with `F` contractible. Then
pullback along `pr₁ ∘ e : E → Y` is bijective, `Hʲ(Y; M) ≅ Hʲ(E; M)`, in every degree `j`, as the
projection `Y × F → Y` is a homotopy equivalence too. -/
theorem bijective_cohomologyMap_fst_comp_of_homotopyEquiv {Y E : Type (max u u')}
    [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace E] [CompactSpace E] {F : Type u'}
    [TopologicalSpace F] [CompactSpace F] [ContractibleSpace F]
    (e : ContinuousMap.HomotopyEquiv E (Y × F)) (j : ℕ) :
    Function.Bijective (cohomologyMap R M (ContinuousMap.fst.comp e.toFun) j).hom := by
  have he := ConcreteCategory.bijective_of_isIso (cohomologyIsoOfHomotopyEquiv R M e j).hom
  have hfst := ConcreteCategory.bijective_of_isIso (cohomologyIsoOfHomotopyEquiv R M
    (ContinuousMap.HomotopyEquiv.prodContractible Y F) j).hom
  rw [cohomologyIsoOfHomotopyEquiv_hom] at he
  rw [cohomologyIsoOfHomotopyEquiv_hom, ContinuousMap.HomotopyEquiv.prodContractible_toFun] at hfst
  convert he.comp hfst using 1
  exact funext (cohomologyMap_comp_apply (R := R) (M := M) ContinuousMap.fst e.toFun j)

variable {Y : Type u} [TopologicalSpace Y] [CompactSpace Y] {E : Type u} [TopologicalSpace E]
  [CompactSpace E] {N : Type} {p : C(E, Y × (N → I))}

variable (R M) in
/-- **A space fibre homotopy equivalent to `Y × [0, 1]^N` has the cohomology of `Y`.** Let
`p : E → Y × [0, 1]^N` be a map between compact spaces which is fibre homotopy equivalent over
`Y × [0, 1]^N` to the identity. Then pullback along `pr₁ ∘ p : E → Y` is bijective,
`Hʲ(Y; M) ≅ Hʲ(E; M)`, in every degree `j`: `p` is a homotopy equivalence, and the cube is
contractible (`TauCeti.AlexanderSpanier.bijective_cohomologyMap_fst_comp_of_homotopyEquiv`). -/
theorem bijective_cohomologyMap_fst_comp_of_fiberHomotopyEquiv
    (Φ : FiberHomotopyEquiv p (ContinuousMap.id (Y × (N → I)))) (j : ℕ) :
    Function.Bijective (cohomologyMap R M (ContinuousMap.fst.comp p) j).hom := by
  have hp : Φ.toFun = p := (ContinuousMap.id_comp _).symm.trans Φ.comp_toFun
  have hΦ : Φ.toHomotopyEquiv.toFun = p :=
    ContinuousMap.ext fun e ↦ (Φ.toHomotopyEquiv_apply e).trans (by rw [hp])
  simpa only [hΦ] using bijective_cohomologyMap_fst_comp_of_homotopyEquiv R M Φ.toHomotopyEquiv j

end FiberHomotopyEquiv

/-! ### Cube pairs -/

section Cube

variable {R : Type w} [CommRing R] {Λ : Type v} [Ring Λ] [Algebra R Λ]
variable {Y : Type u} [UniformSpace Y] [CompactSpace Y]

omit [CompactSpace Y] in
/-- The cohomology of a compact space `Y` is the cohomology of the product of `Y` with a point,
here the cube `[0, 1]^∅`, through the projection. -/
private lemma bijective_cohomologyMap_fst_pempty (j : ℕ) :
    Function.Bijective
      (cohomologyMap R Λ (ContinuousMap.fst : C(Y × (PEmpty.{1} → I), Y)) j).hom := by
  let s : C(Y, Y × (PEmpty.{1} → I)) := ⟨fun y ↦ (y, isEmptyElim), by fun_prop⟩
  have h₁ : (ContinuousMap.fst : C(Y × (PEmpty.{1} → I), Y)).comp s = ContinuousMap.id Y := rfl
  have h₂ : s.comp (ContinuousMap.fst : C(Y × (PEmpty.{1} → I), Y)) = ContinuousMap.id _ :=
    ContinuousMap.ext fun p ↦ Prod.ext rfl (funext isEmptyElim)
  refine Function.bijective_iff_has_inverse.2 ⟨(cohomologyMap R Λ s j).hom, fun c ↦ ?_, fun c ↦ ?_⟩
  · rw [← cohomologyMap_comp_apply, h₁, cohomologyMap_id, ModuleCat.id_apply]
  · rw [← cohomologyMap_comp_apply, h₂, cohomologyMap_id, ModuleCat.id_apply]

omit [CompactSpace Y] in
/-- Over the empty subspace, cup product with the class corresponding to the unit class is
pullback along `π`, read in relative cohomology: it is bijective when pullback along `π` is. -/
private lemma bijective_relativeCohomologyCup_empty {X : Type u} [TopologicalSpace X]
    (π : C(X, Y)) (hπ : ∀ j, Function.Bijective (cohomologyMap R Λ π j).hom) (j : ℕ) :
    Function.Bijective fun v : cohomology R Y Λ j ↦
      relativeCohomologyCup R Λ (∅ : Set X) j 0 (j + 0) rfl ((cohomologyMap R Λ π j).hom v)
        ((inv (relativeCohomologyMap R Λ (∅ : Set X) 0)).hom (cohomologyOne R X Λ)) := by
  refine ((ConcreteCategory.bijective_of_isIso
    (relativeCohomologyMap R Λ (∅ : Set X) (j + 0))).of_comp_iff' _).1 ?_
  convert hπ j using 1
  funext v
  rw [Function.comp_apply, relativeCohomologyMap_relativeCohomologyCup, IsIso.inv_hom_id_apply]
  exact cohomologyCup_cohomologyOne _

variable (R Λ Y) in
/-- The cube pair `(Y × [0, 1]^N, Y × ∂[0, 1]^N)` has a class of degree `K` such that cup product
with it of pullbacks along the projection to `Y` is bijective in every degree. -/
private def HasCubeClass (N : Type) (K : ℕ) : Prop :=
  ∃ u : relativeCohomology R Λ (Set.univ ×ˢ Cube.boundary N : Set (Y × (N → I))) K,
    ∀ j, Function.Bijective fun v : cohomology R Y Λ j ↦
      relativeCohomologyCup R Λ _ j K (j + K) rfl ((cohomologyMap R Λ ContinuousMap.fst j).hom v) u

omit [CompactSpace Y] in
/-- Shifted cup modules transport along homeomorphisms of pairs of compact spaces with closed
subspaces. -/
private lemma bijective_relativeCohomologyCup_homologyMap_homeomorph {X X' : Type u}
    [TopologicalSpace X] [TopologicalSpace X'] [CompactSpace X] [CompactSpace X'] {A : Set X}
    {A' : Set X'} (hA : IsClosed A) (hA' : IsClosed A') (h : X' ≃ₜ X) (hf : Set.MapsTo h A' A)
    (hg : Set.MapsTo h.symm A A') (π : C(X, Y)) {K : ℕ} (u : relativeCohomology R Λ A K) {j : ℕ}
    (hu : Function.Bijective fun v : cohomology R Y Λ j ↦
      relativeCohomologyCup R Λ A j K (j + K) rfl ((cohomologyMap R Λ π j).hom v) u) :
    Function.Bijective fun v : cohomology R Y Λ j ↦
      relativeCohomologyCup R Λ A' j K (j + K) rfl
        ((cohomologyMap R Λ (π.comp h.toContinuousMap) j).hom v)
        ((homologyMap (relativeCochainComplexMap R Λ A A' h.toContinuousMap hf) K).hom u) :=
  bijective_relativeCohomologyCup_homologyMap_of_homotopicWith hA hA' hf hg
    (by rw [h.symm_comp_toContinuousMap]; exact .refl _ (Set.mapsTo_id _))
    (by rw [h.toContinuousMap_comp_symm]; exact .refl _ (Set.mapsTo_id _)) π u hu

/-- With no coordinates the boundary of the cube is empty, and the unit class works. -/
private lemma hasCubeClass_pempty : HasCubeClass R Λ Y PEmpty.{1} 0 := by
  have hempty : (Set.univ ×ˢ Cube.boundary PEmpty.{1} : Set (Y × (PEmpty.{1} → I))) = ∅ := by
    rw [Cube.boundary_eq_empty, Set.prod_empty]
  exact ⟨_, fun j ↦ bijective_relativeCohomologyCup_homologyMap_homeomorph isClosed_empty
    (hempty ▸ isClosed_empty) (.refl _) (fun _ hp ↦ (hempty ▸ hp : _ ∈ (∅ : Set _)))
    (Set.mapsTo_empty _ _) ContinuousMap.fst _
    (bijective_relativeCohomologyCup_empty _ bijective_cohomologyMap_fst_pempty j)⟩

/-- Cube classes transport along bijections of the coordinates. -/
private lemma HasCubeClass.of_equiv {α β : Type} [Finite α] (e : α ≃ β) {K : ℕ}
    (h : HasCubeClass R Λ Y α K) : HasCubeClass R Λ Y β K := by
  obtain ⟨u, hu⟩ := h
  have : Finite β := .of_equiv α e
  let H : Y × (β → I) ≃ₜ Y × (α → I) :=
    ((Homeomorph.refl Y).prodCongr (Homeomorph.piCongrLeft (Y := fun _ : β ↦ I) e)).symm
  have hf : Set.MapsTo H (Set.univ ×ˢ Cube.boundary β) (Set.univ ×ˢ Cube.boundary α) := by
    rintro p ⟨-, i, hi⟩
    exact ⟨trivial, e.symm i, by simpa [H] using hi⟩
  have hg : Set.MapsTo H.symm (Set.univ ×ˢ Cube.boundary α) (Set.univ ×ˢ Cube.boundary β) := by
    rintro p ⟨-, i, hi⟩
    exact ⟨trivial, e i, by simpa [H] using hi⟩
  exact ⟨_, fun j ↦ bijective_relativeCohomologyCup_homologyMap_homeomorph
    (isClosed_univ.prod Cube.isClosed_boundary) (isClosed_univ.prod Cube.isClosed_boundary) H hf
    hg ContinuousMap.fst u (hu j)⟩

/-- One more coordinate: suspend the cube class, and identify `[0, 1]^{Option α}` with
`[0, 1]^α × [0, 1]`. -/
private lemma HasCubeClass.option {α : Type} [Finite α] {K : ℕ} (h : HasCubeClass R Λ Y α K) :
    HasCubeClass R Λ Y (Option α) (K + 1) := by
  obtain ⟨u, hu⟩ := h
  have hD := (isClosed_univ (X := Y)).prod (Cube.isClosed_boundary (N := α))
  let H : Y × (Option α → I) ≃ₜ (Y × (α → I)) × I :=
    ((Homeomorph.refl Y).prodCongr ((piOptionEquivProdHomeomorph fun _ : Option α ↦ I).trans
      (Homeomorph.prodComm I (α → I)))).trans (Homeomorph.prodAssoc Y (α → I) I).symm
  have hH (p : Y × (Option α → I)) :
      H p ∈ relativeCylinderBoundary (Set.univ ×ˢ Cube.boundary α) ↔
        p ∈ Set.univ ×ˢ Cube.boundary (Option α) := by
    simp [H, ← Homeomorph.coe_symm_toEquiv, Cube.boundary_option_iff, or_assoc]
  have hf : Set.MapsTo H (Set.univ ×ˢ Cube.boundary (Option α))
      (relativeCylinderBoundary (Set.univ ×ˢ Cube.boundary α)) := fun p hp ↦ (hH p).2 hp
  have hg : Set.MapsTo H.symm (relativeCylinderBoundary (Set.univ ×ˢ Cube.boundary α))
      (Set.univ ×ˢ Cube.boundary (Option α)) := fun q hq ↦
    (hH _).1 (by rwa [Homeomorph.apply_symm_apply])
  exact ⟨_, fun j ↦ bijective_relativeCohomologyCup_homologyMap_homeomorph
    (isClosed_relativeCylinderBoundary hD) (isClosed_univ.prod Cube.isClosed_boundary) H hf hg
    (ContinuousMap.fst.comp ContinuousMap.fst) (relativeSuspension R Λ hD _ u)
    (bijective_relativeCohomologyCup_relativeSuspension hD ContinuousMap.fst u (hu j))⟩

/-- **The shifted cup module of the cube pair.** Let `Y` be a compact uniform space, for instance a
compact metric space, and let `N` be a finite type with `K` elements. There is a class
`u ∈ H^K(Y × [0, 1]^N, Y × ∂[0, 1]^N; Λ)` such that cup product with `u` of the pullback along the
projection `p : Y × [0, 1]^N → Y` is a bijection

`Hʲ(Y; Λ) → H^{j+K}(Y × [0, 1]^N, Y × ∂[0, 1]^N; Λ)`, `v ↦ p^* v ⌣ u`,

in every degree `j`. -/
theorem exists_bijective_relativeCohomologyCup_cubeBoundary (N : Type) [Fintype N] :
    ∃ u : relativeCohomology R Λ (Set.univ ×ˢ Cube.boundary N : Set (Y × (N → I)))
        (Fintype.card N),
      ∀ j, Function.Bijective fun v : cohomology R Y Λ j ↦
        relativeCohomologyCup R Λ _ j (Fintype.card N) (j + Fintype.card N) rfl
          ((cohomologyMap R Λ ContinuousMap.fst j).hom v) u := by
  suffices h : ∀ K, Fintype.card N = K → HasCubeClass R Λ Y N K from h _ rfl
  refine Fintype.induction_empty_option (P := fun N _ ↦ ∀ K, Fintype.card N = K →
    HasCubeClass R Λ Y N K) ?_ ?_ ?_ N
  · intro α β _ e ih K hK
    have : Finite α := .of_equiv β e.symm
    exact (ih K ((@Fintype.card_congr _ _ (Fintype.ofEquiv β e.symm) _ e).trans hK)).of_equiv e
  · intro K hK
    obtain rfl : K = 0 := hK.symm.trans Fintype.card_eq_zero
    exact hasCubeClass_pempty
  · intro α _ ih K hK
    rw [Fintype.card_option] at hK
    subst hK
    exact (ih _ rfl).option

/-! ### Fibre homotopy equivalences with a cube pair -/

variable {E : Type u} [TopologicalSpace E] [CompactSpace E] {N : Type} [Fintype N]
  {p : C(E, Y × (N → I))}

/-- **The shifted cup module of a space fibre homotopy equivalent to a cube pair.** Let `Y` be a
compact uniform space, `N` a finite type with `K` elements, and `p : E → Y × [0, 1]^N` a map from
a compact space which is fibre homotopy equivalent over `Y × [0, 1]^N` to the identity. Put
`L = p⁻¹(Y × ∂[0, 1]^N)`. There is a class `u ∈ H^K(E, L; Λ)` such that in every degree `j`, cup
product with `u` is bijective both on pullbacks along `pr₁ ∘ p : E → Y` and on all of `Hʲ(E; Λ)`:

`Hʲ(Y; Λ) → H^{j+K}(E, L; Λ)`, `v ↦ (pr₁ ∘ p)^* v ⌣ u`, and
`Hʲ(E; Λ) → H^{j+K}(E, L; Λ)`, `w ↦ w ⌣ u`.

The class `u` is the pullback along `p` of the class of the cube pair
(`TauCeti.AlexanderSpanier.exists_bijective_relativeCohomologyCup_cubeBoundary`). -/
theorem exists_bijective_relativeCohomologyCup_preimage_cubeBoundary
    (Φ : FiberHomotopyEquiv p (ContinuousMap.id (Y × (N → I)))) :
    ∃ u : relativeCohomology R Λ (p ⁻¹' (Set.univ ×ˢ Cube.boundary N)) (Fintype.card N),
      ∀ j, Function.Bijective (fun v : cohomology R Y Λ j ↦
          relativeCohomologyCup R Λ _ j (Fintype.card N) (j + Fintype.card N) rfl
            ((cohomologyMap R Λ (ContinuousMap.fst.comp p) j).hom v) u) ∧
        Function.Bijective fun w : cohomology R E Λ j ↦
          relativeCohomologyCup R Λ _ j (Fintype.card N) (j + Fintype.card N) rfl w u := by
  set A : Set (Y × (N → I)) := Set.univ ×ˢ Cube.boundary N
  have hA : IsClosed A := isClosed_univ.prod Cube.isClosed_boundary
  have hp : Φ.toFun = p := (ContinuousMap.id_comp _).symm.trans Φ.comp_toFun
  have hpinv : p.comp Φ.invFun = ContinuousMap.id _ := Φ.comp_invFun
  have hf : Set.MapsTo p (p ⁻¹' A) A := fun _ he ↦ he
  have hg : Set.MapsTo Φ.invFun A (p ⁻¹' A) := fun x hx ↦ by
    rwa [Set.mem_preimage, ← ContinuousMap.comp_apply, hpinv, ContinuousMap.id_apply]
  -- The homotopies of the fibre homotopy equivalence preserve the preimage of every base subset.
  have hgf : (Φ.invFun.comp p).HomotopicWith (.id E)
      fun k ↦ Set.MapsTo k (p ⁻¹' A) (p ⁻¹' A) := by
    simpa only [hp] using Φ.invFun_comp_toFun_homotopicWith_mapsTo_preimage A
  have hfg : (p.comp Φ.invFun).HomotopicWith (.id _) fun k ↦ Set.MapsTo k A A := by
    rw [hpinv]
    exact .refl _ (Set.mapsTo_id _)
  obtain ⟨u₀, hu₀⟩ := exists_bijective_relativeCohomologyCup_cubeBoundary (R := R) (Λ := Λ)
    (Y := Y) N
  refine ⟨(homologyMap (relativeCochainComplexMap R Λ A (p ⁻¹' A) p hf) _).hom u₀, fun j ↦ ?_⟩
  have h₁ := bijective_relativeCohomologyCup_homologyMap_of_homotopicWith hA
    (hA.preimage p.continuous) hf hg hgf hfg ContinuousMap.fst u₀ (hu₀ j)
  exact ⟨h₁, (Function.Bijective.of_comp_iff _
    (bijective_cohomologyMap_fst_comp_of_fiberHomotopyEquiv R Λ Φ j)).1 h₁⟩

end Cube

end TauCeti.AlexanderSpanier
