/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Section
public import TauCeti.Algebra.Coalgebra.Comodule.Abelian
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Adjunction
public import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Induction along a product decomposition

Let `f : C → D` be a morphism of coalgebras and let `V` be a `D`-comodule. The induced comodule
`Ind_f V` is the cotensor product of `V` and `C`, so it is usually not possible to read off its
underlying module. This file treats the case in which there is a linear map `g : C → W` such that
`(f ⊗ g) ∘ Δ : C → D ⊗ W` is bijective. In this case `v ⊗ c ↦ v ⊗ g c` is an isomorphism
`Ind_f V ≃ V ⊗ W`, natural in `V`. Thus induction along `f` is exact, and it preserves finite
comodules if `W` is finite.

For a short exact sequence `1 → N → G → Q → 1` of affine groups with a regular section
`s : Q → G`, the multiplication `N × Q → G`, `(n, q) ↦ n s(q)`, is an isomorphism of schemes. Its
coordinate map has the form `(f ⊗ g) ∘ Δ`. It follows that induction from `N` to `G` is exact.

## Main definitions

* `TauCeti.Comodule.mapComul`: the map `(f ⊗ g) ∘ Δ`.
* `TauCeti.Comodule.inducedEquivOfBijective`: the isomorphism `Ind_f V ≃ V ⊗ W`.

## Main results

* `TauCeti.Comodule.inducedEquivOfBijective_inducedMap`: the isomorphism is natural.
* `TauCeti.Comodule.inducedMap_surjective_of_bijective`: induction preserves surjections.
* `TauCeti.Comodule.finite_induced_of_bijective`: induction preserves finite comodules if `W` is
  finite.
* `TauCeti.ComoduleCat.preservesEpimorphisms_inducedFunctor_of_bijective`: induction is exact.
* `TauCeti.CommHopfAlgCat.IsShortExact.preservesEpimorphisms_inducedFunctor`: induction from a
  normal subgroup is exact if the quotient map has a regular section.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3.3, I.5.13 and I.8.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

namespace Comodule

variable {R C D V V' W : Type*} [CommRing R]
variable [AddCommGroup C] [Module R C] [Coalgebra R C]
variable [AddCommGroup D] [Module R D] [Coalgebra R D]
variable [AddCommGroup V] [Module R V] [Comodule R D V]
variable [AddCommGroup V'] [Module R V'] [Comodule R D V']
variable [AddCommGroup W] [Module R W]

/-- The map `(f ⊗ g) ∘ Δ : C → D ⊗ W`, `c ↦ ∑ f c₁ ⊗ g c₂`, for a morphism of coalgebras
`f : C → D` and a linear map `g : C → W`. -/
noncomputable def mapComul (f : C →ₗc[R] D) (g : C →ₗ[R] W) : C →ₗ[R] D ⊗[R] W :=
  TensorProduct.map (f : C →ₗ[R] D) g ∘ₗ Coalgebra.comul

/-- The value of `(f ⊗ g) ∘ Δ`. -/
theorem mapComul_apply (f : C →ₗc[R] D) (g : C →ₗ[R] W) (c : C) :
    mapComul f g c = TensorProduct.map (f : C →ₗ[R] D) g (Coalgebra.comul (R := R) c) :=
  (rfl)

/-- The counit of `D` recovers `g` from `(f ⊗ g) ∘ Δ`. -/
@[simp]
theorem lid_rTensor_counit_mapComul (f : C →ₗc[R] D) (g : C →ₗ[R] W) (c : C) :
    TensorProduct.lid R W ((Coalgebra.counit (R := R) (A := D)).rTensor W (mapComul f g c)) =
      g c := by
  have h : (Coalgebra.counit (R := R) (A := D)).rTensor W ∘ₗ TensorProduct.map (f : C →ₗ[R] D) g =
      g.lTensor R ∘ₗ (Coalgebra.counit (R := R) (A := C)).rTensor C :=
    TensorProduct.ext' fun a b ↦ by simp
  rw [mapComul_apply]
  refine (congrArg _ (LinearMap.congr_fun h _)).trans ?_
  rw [LinearMap.comp_apply, Coalgebra.rTensor_counit_comul]
  simp

/-- The map `(f ⊗ g) ∘ Δ` is a morphism of left `D`-comodules. -/
private theorem lTensor_mapComul (f : C →ₗc[R] D) (g : C →ₗ[R] W) (c : C) :
    (mapComul f g).lTensor D ((f : C →ₗ[R] D).rTensor C (Coalgebra.comul c)) =
      TensorProduct.assoc R D D W
        ((Coalgebra.comul (R := R) (A := D)).rTensor W (mapComul f g c)) := by
  have h₁ : (mapComul f g).lTensor D ∘ₗ (f : C →ₗ[R] D).rTensor C =
      TensorProduct.map (f : C →ₗ[R] D) (TensorProduct.map (f : C →ₗ[R] D) g) ∘ₗ
        (Coalgebra.comul (R := R) (A := C)).lTensor C :=
    TensorProduct.ext' fun a b ↦ by simp [mapComul_apply]
  have h₂ : (TensorProduct.assoc R D D W).toLinearMap ∘ₗ
      (Coalgebra.comul (R := R) (A := D)).rTensor W ∘ₗ TensorProduct.map (f : C →ₗ[R] D) g =
      TensorProduct.map (f : C →ₗ[R] D) (TensorProduct.map (f : C →ₗ[R] D) g) ∘ₗ
        (TensorProduct.assoc R C C C).toLinearMap ∘ₗ
          (Coalgebra.comul (R := R) (A := C)).rTensor C := by
    refine TensorProduct.ext' fun a b ↦ ?_
    have ha : Coalgebra.comul (R := R) (f a) =
        TensorProduct.map (f : C →ₗ[R] D) (f : C →ₗ[R] D) (Coalgebra.comul a) :=
      (LinearMap.congr_fun f.map_comp_comul a).symm
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul,
      LinearMap.rTensor_tmul]
    rw [show (f : C →ₗ[R] D) a = f a from rfl, ha]
    induction Coalgebra.comul (R := R) a with
    | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
    | tmul x y => simp
  refine (LinearMap.congr_fun h₁ _).trans (Eq.trans ?_ (LinearMap.congr_fun h₂ _).symm)
  exact congrArg _ (Coalgebra.coassoc_apply c).symm

variable {f : C →ₗc[R] D} {g : C →ₗ[R] W}

omit [Coalgebra R C] [Coalgebra R D] [Comodule R D V] in
private theorem lTensor_assoc_symm (B : C →ₗ[R] D ⊗[R] C) {X : Type*} [AddCommGroup X] [Module R X]
    (φ : C →ₗ[R] X) (t : V ⊗[R] C) :
    φ.lTensor (V ⊗[R] D) ((TensorProduct.assoc R V D C).symm (B.lTensor V t)) =
      (TensorProduct.assoc R V D X).symm ((φ.lTensor D ∘ₗ B).lTensor V t) := by
  induction t with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v c =>
    simp only [LinearMap.lTensor_tmul, LinearMap.comp_apply]
    induction B c with
    | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
    | tmul d c => simp

/-- Coassociativity of `V`, with a factor `W` on the right. -/
private theorem rTensor_coact_assoc (x : V ⊗[R] W) :
    (coact (R := R) (C := D) (M := V)).rTensor (D ⊗[R] W)
        (TensorProduct.assoc R V D W ((coact (R := R) (C := D) (M := V)).rTensor W x)) =
      (TensorProduct.assoc R V D (D ⊗[R] W)).symm
        (((TensorProduct.assoc R D D W).toLinearMap ∘ₗ
          (Coalgebra.comul (R := R) (A := D)).rTensor W).lTensor V
            (TensorProduct.assoc R V D W ((coact (R := R) (C := D) (M := V)).rTensor W x))) := by
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v w =>
    have h₁ (y : V ⊗[R] D) : (coact (R := R) (C := D) (M := V)).rTensor (D ⊗[R] W)
        (TensorProduct.assoc R V D W (y ⊗ₜ w)) = TensorProduct.assoc R (V ⊗[R] D) D W
          ((coact (R := R) (C := D) (M := V)).rTensor D y ⊗ₜ w) := by
      induction y with
      | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
      | tmul v d => simp
    have h₂ (y : V ⊗[R] D) : (TensorProduct.assoc R V D (D ⊗[R] W)).symm
        (((TensorProduct.assoc R D D W).toLinearMap ∘ₗ
          (Coalgebra.comul (R := R) (A := D)).rTensor W).lTensor V
            (TensorProduct.assoc R V D W (y ⊗ₜ w))) = TensorProduct.assoc R (V ⊗[R] D) D W
          ((TensorProduct.assoc R V D D).symm
            ((Coalgebra.comul (R := R) (A := D)).lTensor V y) ⊗ₜ w) := by
      induction y with
      | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
      | tmul v d =>
        simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply,
          LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap]
        induction Coalgebra.comul (R := R) d with
        | add x y hx hy =>
          simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, hx, hy]
        | tmul x y => simp
    rw [LinearMap.rTensor_tmul, h₁, h₂, ← coassoc_apply, LinearEquiv.symm_apply_apply]

variable [Module.Flat R C]

/-- On the induced comodule, `id ⊗ (f ⊗ g) ∘ Δ` is the coaction applied to `id ⊗ g`. -/
private theorem lTensor_mapComul_of_mem {t : V ⊗[R] C} (ht : t ∈ induced f V) :
    (mapComul f g).lTensor V t = TensorProduct.assoc R V D W
      ((coact (R := R) (C := D) (M := V)).rTensor W (g.lTensor V t)) := by
  have h := congrArg (g.lTensor (V ⊗[R] D)) ((mem_induced_iff f).mp ht)
  rw [lTensor_assoc_symm, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
    ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply] at h
  rw [h, LinearEquiv.apply_symm_apply]
  congr 2
  rw [← LinearMap.comp_assoc, LinearMap.lTensor_comp_rTensor]
  rfl

private theorem mem_induced_of_lTensor_mapComul (hg : Function.Bijective (mapComul f g))
    {t : V ⊗[R] C} {x : V ⊗[R] W}
    (ht : (mapComul f g).lTensor V t =
      TensorProduct.assoc R V D W ((coact (R := R) (C := D) (M := V)).rTensor W x)) :
    t ∈ induced f V := by
  rw [mem_induced_iff]
  apply (LinearEquiv.lTensor (V ⊗[R] D) (LinearEquiv.ofBijective _ hg)).injective
  change (mapComul f g).lTensor (V ⊗[R] D) _ = (mapComul f g).lTensor (V ⊗[R] D) _
  rw [lTensor_assoc_symm, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
    ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, ht, rTensor_coact_assoc, ← ht,
    ← LinearMap.lTensor_comp_apply]
  congr 3
  exact LinearMap.ext fun c ↦ (lTensor_mapComul f g c).symm

omit [Module.Flat R C] in
private theorem lTensor_eq_of_lTensor_mapComul {t : V ⊗[R] C} {x : V ⊗[R] W}
    (ht : (mapComul f g).lTensor V t =
      TensorProduct.assoc R V D W ((coact (R := R) (C := D) (M := V)).rTensor W x)) :
    g.lTensor V t = x := by
  let ε : D ⊗[R] W →ₗ[R] W :=
    (TensorProduct.lid R W).toLinearMap ∘ₗ (Coalgebra.counit (R := R) (A := D)).rTensor W
  have hg : g = ε ∘ₗ mapComul f g :=
    LinearMap.ext fun c ↦ (lid_rTensor_counit_mapComul f g c).symm
  rw [hg, LinearMap.lTensor_comp_apply, ht]
  clear ht
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v w =>
    have h (y : V ⊗[R] D) : ε.lTensor V (TensorProduct.assoc R V D W (y ⊗ₜ w)) =
        TensorProduct.rid R V ((Coalgebra.counit (R := R) (A := D)).lTensor V y) ⊗ₜ w := by
      induction y with
      | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
      | tmul v d => simp [ε, TensorProduct.smul_tmul]
    rw [LinearMap.rTensor_tmul, h, lTensor_counit_coact, TensorProduct.rid_tmul, one_smul]

/-- **Induction along a product decomposition.** Let `f : C → D` be a morphism of coalgebras and
let `g : C → W` be a linear map such that `(f ⊗ g) ∘ Δ : C → D ⊗ W` is bijective. Then
`v ⊗ c ↦ v ⊗ g c` is an isomorphism `Ind_f V ≃ V ⊗ W`. -/
noncomputable def inducedEquivOfBijective (hg : Function.Bijective (mapComul f g)) :
    induced f V ≃ₗ[R] V ⊗[R] W :=
  LinearEquiv.ofBijective (g.lTensor V ∘ₗ SMulMemClass.subtype (induced f V)) <| by
    have hinj : Function.Injective ((mapComul f g).lTensor V) :=
      (LinearEquiv.lTensor V (LinearEquiv.ofBijective _ hg)).injective
    refine ⟨(injective_iff_map_eq_zero _).2 fun t ht ↦ Subtype.ext (hinj ?_), fun x ↦ ?_⟩
    · have ht' : g.lTensor V (t : V ⊗[R] C) = 0 := ht
      rw [lTensor_mapComul_of_mem t.property, ht']
      simp
    · obtain ⟨t, ht⟩ := (LinearEquiv.lTensor V (LinearEquiv.ofBijective _ hg)).surjective
        (TensorProduct.assoc R V D W ((coact (R := R) (C := D) (M := V)).rTensor W x))
      refine ⟨⟨t, mem_induced_of_lTensor_mapComul hg ht⟩, ?_⟩
      exact lTensor_eq_of_lTensor_mapComul ht

/-- The equivalence is `v ⊗ c ↦ v ⊗ g c`. -/
@[simp]
theorem inducedEquivOfBijective_apply (hg : Function.Bijective (mapComul f g)) (t : induced f V) :
    inducedEquivOfBijective hg t = g.lTensor V (t : V ⊗[R] C) :=
  (rfl)

/-- The equivalence `Ind_f V ≃ V ⊗ W` is natural in `V`. -/
theorem inducedEquivOfBijective_inducedMap (hg : Function.Bijective (mapComul f g))
    (h : Hom R D V V') (t : induced f V) :
    inducedEquivOfBijective hg (inducedMap f h t) =
      h.toLinearMap.rTensor W (inducedEquivOfBijective hg t) := by
  rw [inducedEquivOfBijective_apply, inducedEquivOfBijective_apply, coe_inducedMap_apply,
    ← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
    LinearMap.rTensor_comp_lTensor]

/-- If `(f ⊗ g) ∘ Δ` is bijective, then induction along `f` preserves surjective morphisms. -/
theorem inducedMap_surjective_of_bijective (hg : Function.Bijective (mapComul f g))
    {h : Hom R D V V'} (hh : Function.Surjective h) : Function.Surjective (inducedMap f h) := by
  intro t
  obtain ⟨x, hx⟩ := LinearMap.rTensor_surjective W (g := h.toLinearMap) hh
    (inducedEquivOfBijective hg t)
  refine ⟨(inducedEquivOfBijective hg).symm x, (inducedEquivOfBijective hg).injective ?_⟩
  rw [inducedEquivOfBijective_inducedMap, LinearEquiv.apply_symm_apply, hx]

/-- If `(f ⊗ g) ∘ Δ : C → D ⊗ W` is bijective and `W` is finite, then induction along `f`
preserves finite comodules. -/
theorem finite_induced_of_bijective [Module.Finite R V] [Module.Finite R W]
    (hg : Function.Bijective (mapComul f g)) : Module.Finite R (induced f V) :=
  Module.Finite.equiv (inducedEquivOfBijective (V := V) hg).symm

end Comodule

universe u v w y

/-- If `(f ⊗ g) ∘ Δ` is bijective, then induction along `f` is exact: it preserves epimorphisms,
and it preserves limits because it is a right adjoint. -/
theorem ComoduleCat.preservesEpimorphisms_inducedFunctor_of_bijective {R : Type u} [CommRing R]
    {C : Type v} [AddCommGroup C] [Module R C] [Coalgebra R C] [Module.Flat R C]
    {D : Type w} [AddCommGroup D] [Module R D] [Coalgebra R D]
    {W : Type*} [AddCommGroup W] [Module R W] {f : C →ₗc[R] D} {g : C →ₗ[R] W}
    (hg : Function.Bijective (Comodule.mapComul f g)) :
    (inducedFunctor.{u, v, w, y} f).PreservesEpimorphisms where
  preserves {X Y} h _ := by
    have hh : Function.Surjective h :=
      (ModuleCat.epi_iff_surjective _).1 ((forget₂ _ (ModuleCat.{y} R)).map_epi h)
    exact ConcreteCategory.epi_of_surjective _ (Comodule.inducedMap_surjective_of_bijective hg hh)

namespace CommHopfAlgCat.IsShortExact

variable {R : Type u} [CommRing R] {Q G N : _root_.CommHopfAlgCat.{v} R} {p : Q ⟶ G} {i : G ⟶ N}

/-- For a short exact sequence `1 → N → G → Q → 1` of affine groups with a regular section `s` of
`G → Q`, the map `(i ⊗ s) ∘ Δ : O(G) → O(N) ⊗ O(Q)` is bijective. -/
theorem bijective_mapComul (h : IsShortExact p i) (s : G →ₐ[R] Q)
    (hs : s.comp p.hom.toAlgHom = AlgHom.id R Q) :
    Function.Bijective (Comodule.mapComul i.hom.toCoalgHom s.toLinearMap) := by
  have e : ⇑(Comodule.mapComul i.hom.toCoalgHom s.toLinearMap) = sectionProductAlgHom i s := by
    funext x
    rw [Comodule.mapComul_apply, sectionProductAlgHom_def]
    rfl
  rw [e]
  exact h.sectionProductAlgHom_bijective s hs

/-- **Induction from a normal subgroup is exact if the quotient map has a regular section.** This
holds for a split extension, and for a subgroup of finite index whose cosets have representatives
over the base. -/
theorem preservesEpimorphisms_inducedFunctor [Module.Flat R G]
    (h : IsShortExact p i) (s : G →ₐ[R] Q) (hs : s.comp p.hom.toAlgHom = AlgHom.id R Q) :
    (ComoduleCat.inducedFunctor.{u, v, v, y} i.hom.toCoalgHom).PreservesEpimorphisms :=
  ComoduleCat.preservesEpimorphisms_inducedFunctor_of_bijective (h.bijective_mapComul s hs)

end CommHopfAlgCat.IsShortExact

end TauCeti
