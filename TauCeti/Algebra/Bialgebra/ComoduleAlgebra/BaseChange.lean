/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Galois.Basic
public import TauCeti.Algebra.Coalgebra.Convolution
public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Basic
public import TauCeti.RingTheory.TensorProduct.AlgEquiv

import TauCeti.Algebra.TensorProduct.MapLinear
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Base change of Hopf–Galois extensions

Let `H` be an `R`-bialgebra and `A` a commutative `H`-comodule algebra, with an `R`-algebra `B`
acting on `A` by coinvariants, so that `G = Spec H` acts on `X = Spec A` over `Y = Spec B`. For a
`B`-algebra `B'`, the base change `X ×_Y Y' = Spec (B' ⊗[B] A)` carries the induced action of `G`:
the coaction of `B' ⊗[B] A` is `b' ⊗ a ↦ b' ⊗ coact(a)`, read in
`B' ⊗[B] (A ⊗[R] H) ≃ (B' ⊗[B] A) ⊗[R] H` (`TauCeti.ComoduleAlgebra.baseChange`). The algebra `B'`
acts on it by coinvariants.

The Galois map of the base change is the base change of the Galois map: under the canonical
isomorphisms

  `(B' ⊗[B] A) ⊗[B'] (B' ⊗[B] A) ≃ B' ⊗[B] (A ⊗[B] A)` and
  `(B' ⊗[B] A) ⊗[R] H ≃ B' ⊗[B] (A ⊗[R] H)`,

it becomes `B' ⊗[B] β` (`TauCeti.ComoduleAlgebra.assoc_comp_galoisMap_baseChange`). Hence the
Galois property is stable under base change, and it descends along faithfully flat base change:
if `B'` is faithfully flat over `B`, then the Galois map of `A` over `B` is injective, surjective
or bijective exactly when that of `B' ⊗[B] A` over `B'` is. Geometrically, the isomorphism
`X × G ≅ X ×_Y X` which makes a faithfully flat `X ⟶ Y` a `G`-torsor can be checked after a
faithfully flat base change `Y' ⟶ Y`. A point of `X` with values in `Y'` identifies `X ×_Y Y'` with
`Y' × G` if the Galois map is bijective
(`TauCeti.ComoduleAlgebra.isBaseChange_map_comp_coactAlgHomOver`).

## Main definitions

* `TauCeti.ComoduleAlgebra.baseChangeCoact`: the coaction `B' ⊗[B] A → (B' ⊗[B] A) ⊗[R] H`, as a
  `B'`-algebra homomorphism.
* `TauCeti.ComoduleAlgebra.baseChange`: the comodule algebra structure on `B' ⊗[B] A`, selected
  explicitly as a local instance.
* `TauCeti.ComoduleAlgebra.baseChangeMkHom`: the comodule morphism `a ↦ b' ⊗ a` from `A` to
  `B' ⊗[B] A`.
* `TauCeti.ComoduleAlgebra.galoisHom`: the Galois map as a morphism of comodules.

## Main results

* `TauCeti.ComoduleAlgebra.baseChangeSelf`: the base change of the regular coaction of `H`.
* `TauCeti.ComoduleAlgebra.algebraMap_mem_coinvariants_baseChange`: `B'` acts on `B' ⊗[B] A` by
  coinvariants.
* `TauCeti.ComoduleAlgebra.assoc_comp_galoisMap_baseChange`: the Galois map of the base change is
  the base change of the Galois map.
* `TauCeti.ComoduleAlgebra.galoisMap_baseChange_bijective`: base change preserves bijectivity of
  the Galois map; `galoisMap_baseChange_surjective` and, for flat `B'`,
  `galoisMap_baseChange_injective` are the one-sided forms.
* `TauCeti.ComoduleAlgebra.galoisMap_baseChange_bijective_iff`: for faithfully flat `B'`, the
  Galois map is bijective if and only if that of the base change is; likewise
  `galoisMap_baseChange_injective_iff` and `galoisMap_baseChange_surjective_iff`.
* `TauCeti.ComoduleAlgebra.galoisMap_bijective_iff_of_isBaseChange`: the same for every comodule
  algebra that is a base change of `A` along `B → B'`.
* `TauCeti.ComoduleAlgebra.isBaseChange_map_comp_coactAlgHomOver`: if the Galois map is bijective,
  the orbit map of a point `A → A'` over `B` exhibits `A' ⊗[R] H` as the base change of `A`.

## References

* H. F. Kreimer and M. Takeuchi, *Hopf algebras and Galois extensions of an algebra*, Indiana Univ.
  Math. J. **30** (1981), 675–692.
* S. Montgomery, *Hopf Algebras and Their Actions on Rings*, CBMS Regional Conference Series in
  Mathematics 82, AMS, 1993, §8.1.
* M. Demazure and A. Grothendieck, *Schémas en groupes (SGA 3)*, Exposé IV, §5.1.
-/

public section

open scoped TensorProduct

namespace TauCeti.ComoduleAlgebra

universe u v w x y z

section Semiring

variable {R : Type u} {H : Type v} {A : Type w} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [CommSemiring A] [Algebra R A] [ComoduleAlgebra R H A]
  {B : Type x} [CommSemiring B] [Algebra R B] [Algebra B A] [IsScalarTower R B A]
  (B' : Type y) [CommSemiring B'] [Algebra R B'] [Algebra B B'] [IsScalarTower R B B']

/-- The coaction of the base change `B' ⊗[B] A` of a comodule algebra along `B → B'`, for an
algebra `B` acting by coinvariants: `b' ⊗ a ↦ b' ⊗ coact(a)`, read in
`(B' ⊗[B] A) ⊗[R] H ≃ B' ⊗[B] (A ⊗[R] H)`. -/
noncomputable def baseChangeCoact (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A) :
    B' ⊗[B] A →ₐ[B'] (B' ⊗[B] A) ⊗[R] H :=
  (Algebra.TensorProduct.assoc R B B' B' A H).symm.toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id B' B') (coactAlgHomOver B hB))

variable {B'}

@[simp]
theorem baseChangeCoact_tmul (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A) (b' : B')
    (a : A) :
    baseChangeCoact B' hB (b' ⊗ₜ a) =
      (Algebra.TensorProduct.assoc R B B' B' A H).symm
        (b' ⊗ₜ Comodule.coact (R := R) (C := H) a) := by
  simp [baseChangeCoact]

/-- On `b' ⊗ a`, the base-changed coaction is the coaction of `a` pushed forward along
`a ↦ b' ⊗ a`. -/
theorem baseChangeCoact_tmul_eq_rTensor (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A)
    (b' : B') (a : A) :
    baseChangeCoact B' hB (b' ⊗ₜ a) =
      ((TensorProduct.mk B B' A b').restrictScalars R).rTensor H
        (Comodule.coact (R := R) (C := H) a) := by
  rw [baseChangeCoact_tmul]
  induction Comodule.coact (R := R) (C := H) a with
  | tmul x h => simp
  | add s t hs ht => simp [TensorProduct.tmul_add, hs, ht]

/-- The base-changed coaction intertwines `a ↦ b' ⊗ a` with the coaction of `A`. -/
private theorem baseChangeCoact_comp_mk (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A)
    (b' : B') :
    ((baseChangeCoact B' hB).restrictScalars R).toLinearMap ∘ₗ
        (TensorProduct.mk B B' A b').restrictScalars R =
      ((TensorProduct.mk B B' A b').restrictScalars R).rTensor H ∘ₗ
        Comodule.coact (R := R) (C := H) (M := A) :=
  LinearMap.ext fun a ↦ baseChangeCoact_tmul_eq_rTensor hB b' a

variable (B') in
/-- The **base change** of a comodule algebra `A` along `B → B'`, for an algebra `B` acting on `A`
by coinvariants: the comodule algebra `B' ⊗[B] A`, whose coaction is
`TauCeti.ComoduleAlgebra.baseChangeCoact`. It is the action of `Spec H` on
`Spec A ×_{Spec B} Spec B'`. It depends on `B`, so it is not a global instance. -/
noncomputable abbrev baseChange (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A) :
    ComoduleAlgebra R H (B' ⊗[B] A) where
  coact := ((baseChangeCoact B' hB).restrictScalars R).toLinearMap
  coassoc := by
    refine LinearMap.ext fun x ↦ ?_
    induction x with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b' a =>
      set φ := (TensorProduct.mk B B' A b').restrictScalars R
      set ρ' := ((baseChangeCoact B' hB).restrictScalars R).toLinearMap
      have hφ : ∀ t, ρ'.rTensor H (φ.rTensor H t) =
          (φ.rTensor H).rTensor H ((Comodule.coact (R := R) (C := H) (M := A)).rTensor H t) := by
        intro t
        rw [← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply]
        exact congrArg (fun f ↦ f.rTensor H t) (baseChangeCoact_comp_mk hB b')
      have hassoc : ∀ s, TensorProduct.assoc R (B' ⊗[B] A) H H ((φ.rTensor H).rTensor H s) =
          φ.rTensor (H ⊗[R] H) (TensorProduct.assoc R A H H s) := by
        intro s
        rw [LinearMap.rTensor_tensor, LinearMap.comp_apply, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
      have hcomm : ∀ u, φ.rTensor (H ⊗[R] H) (Coalgebra.comul.lTensor A u) =
          Coalgebra.comul.lTensor (B' ⊗[B] A) (φ.rTensor H u) := by
        intro u
        rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, ← LinearMap.comp_apply,
          LinearMap.lTensor_comp_rTensor]
      have key := LinearMap.congr_fun (Comodule.coassoc (R := R) (C := H) (M := A)) a
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap] at key ⊢
      have hρ : ρ' (b' ⊗ₜ a) = φ.rTensor H (Comodule.coact (R := R) (C := H) a) :=
        baseChangeCoact_tmul_eq_rTensor hB b' a
      rw [hρ, hφ, hassoc, key, hcomm]
  lTensor_counit_comp_coact := by
    refine LinearMap.ext fun x ↦ ?_
    induction x with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b' a =>
      set φ := (TensorProduct.mk B B' A b').restrictScalars R
      have key := LinearMap.congr_fun (Comodule.lTensor_counit_comp_coact (R := R) (C := H)
        (M := A)) a
      have hcomm : ∀ u, Coalgebra.counit.lTensor (B' ⊗[B] A) (φ.rTensor H u) =
          φ.rTensor R (Coalgebra.counit.lTensor A u) := by
        intro u
        rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.comp_apply,
          LinearMap.rTensor_comp_lTensor]
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.flip_apply,
        TensorProduct.mk_apply] at key ⊢
      rw [AlgHom.toLinearMap_apply, AlgHom.coe_restrictScalars', baseChangeCoact_tmul_eq_rTensor,
        hcomm, key]
      simp [φ]
  coact_one := map_one (baseChangeCoact B' hB)
  coact_mul := map_mul (baseChangeCoact B' hB)

/-- On the base change `B' ⊗[B] A`, the coaction is `TauCeti.ComoduleAlgebra.baseChangeCoact`. -/
@[simp]
theorem coact_baseChange (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A) (x : B' ⊗[B] A) :
    letI := baseChange B' hB
    Comodule.coact (R := R) (C := H) x = baseChangeCoact B' hB x :=
  (rfl)

/-- The base change to `S` of the regular coaction on `H`. For a flat Hopf algebra over a
commutative ring this is the coaction on the trivial torsor. Other coactions on `S ⊗[R] H`
are possible, so this is not an instance. -/
noncomputable abbrev baseChangeSelf (R H S : Type*) [CommSemiring R] [CommSemiring H]
    [Bialgebra R H] [CommSemiring S] [Algebra R S] : ComoduleAlgebra R H (S ⊗[R] H) :=
  baseChange S fun r ↦ (coinvariants R H H).algebraMap_mem r

section Regular

variable {K S : Type*} [CommSemiring K] [Bialgebra R K] [CommSemiring S] [Algebra R S]

attribute [local instance] baseChangeSelf

/-- The base-changed regular coaction fixes scalars from `S`. -/
theorem coactAlgHom_comp_includeLeft :
    (coactAlgHom R K (S ⊗[R] K)).comp (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] K) =
      (Algebra.TensorProduct.includeLeft : S ⊗[R] K →ₐ[R] (S ⊗[R] K) ⊗[R] K).comp
        (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] K) := by
  ext a
  simp [coact_baseChange, Algebra.TensorProduct.one_def]

/-- On the right factor the base-changed regular coaction is translation by the inclusion. -/
theorem coactAlgHom_comp_includeRight :
    (coactAlgHom R K (S ⊗[R] K)).comp (Algebra.TensorProduct.includeRight : K →ₐ[R] S ⊗[R] K) =
      (Algebra.TensorProduct.includeRight : K →ₐ[R] S ⊗[R] K).translatedAlgHom := by
  have hi : (TensorProduct.mk R S K 1).restrictScalars R =
      (Algebra.TensorProduct.includeRight : K →ₐ[R] S ⊗[R] K).toLinearMap :=
    LinearMap.ext fun _ ↦ rfl
  refine AlgHom.ext fun h ↦ ?_
  simp only [AlgHom.translatedAlgHom_apply, AlgHom.comp_apply, coactAlgHom_apply,
    coact_baseChange, Algebra.TensorProduct.includeRight_apply, baseChangeCoact_tmul_eq_rTensor,
    Comodule.instSelf_coact, hi, LinearMap.rTensor_def, Algebra.TensorProduct.map_apply_eq_map,
    AlgHom.toLinearMap_id]

end Regular

/-- The algebra `B'` acts on the base change `B' ⊗[B] A` by coinvariants. -/
theorem algebraMap_mem_coinvariants_baseChange
    (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A) (b' : B') :
    letI := baseChange B' hB
    algebraMap B' (B' ⊗[B] A) b' ∈ coinvariants R H (B' ⊗[B] A) := by
  let := baseChange B' hB
  rw [mem_coinvariants, coact_baseChange, AlgHom.commutes,
    Algebra.TensorProduct.algebraMap_apply]

/-- The map `a ↦ b' ⊗ a` from a comodule algebra to its base change, as a comodule morphism. -/
noncomputable def baseChangeMkHom (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A) (b' : B') :
    letI := baseChange B' hB
    Comodule.Hom R H A (B' ⊗[B] A) :=
  letI := baseChange B' hB
  { toLinearMap := (TensorProduct.mk B B' A b').restrictScalars R
    map_coact := (baseChangeCoact_comp_mk hB b').symm }

@[simp]
theorem baseChangeMkHom_apply (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A) (b' : B')
    (a : A) :
    letI := baseChange B' hB
    baseChangeMkHom hB b' a = b' ⊗ₜ a :=
  (rfl)

section Galois

attribute [local instance] Comodule.cofree

/-- The Galois map `A ⊗[B] A → A ⊗[R] H` as a morphism of comodules. The source is the base change
of `A` along `B → A`, and the target is the cofree comodule. -/
noncomputable def galoisHom (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A) :
    letI := baseChange A hB
    Comodule.Hom R H (A ⊗[B] A) (A ⊗[R] H) :=
  letI := baseChange A hB
  Comodule.Hom.cofreeLift (C := H)
    ((Algebra.TensorProduct.lmul' B (S := A)).restrictScalars R).toLinearMap

@[simp]
theorem galoisHom_apply (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A) (t : A ⊗[B] A) :
    letI := baseChange A hB
    galoisHom hB t = galoisMap B hB t := by
  let := baseChange A hB
  induction t with
  | add t t' h h' => rw [map_add, map_add, h, h']
  | tmul a x =>
    rw [galoisHom, Comodule.Hom.cofreeLift_apply, galoisMap_tmul, coact_baseChange,
      baseChangeCoact_tmul_eq_rTensor]
    induction Comodule.coact (R := R) (C := H) x with
    | add y y' h h' => simp only [map_add, mul_add, h, h']
    | tmul y h => simp

/-- The function of the comodule morphism `galoisHom` is the Galois map. -/
theorem coe_galoisHom (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A) :
    letI := baseChange A hB
    ⇑(galoisHom hB) = galoisMap B hB :=
  funext (galoisHom_apply hB)

end Galois

variable (B')

/-- **The Galois map of a base change is the base change of the Galois map.** Under the
isomorphisms `(B' ⊗[B] A) ⊗[B'] (B' ⊗[B] A) ≃ B' ⊗[B] (A ⊗[B] A)` and
`(B' ⊗[B] A) ⊗[R] H ≃ B' ⊗[B] (A ⊗[R] H)`, the Galois map of `B' ⊗[B] A` over `B'` is
`B' ⊗[B] β`, where `β` is the Galois map of `A` over `B`. -/
theorem assoc_comp_galoisMap_baseChange (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A) :
    letI := baseChange B' hB
    (Algebra.TensorProduct.assoc R B B' B' A H).toAlgHom.comp
        ((galoisMap B' (algebraMap_mem_coinvariants_baseChange hB)).restrictScalars B') =
      (Algebra.TensorProduct.map (AlgHom.id B' B') ((galoisMap B hB).restrictScalars B)).comp
        ((Algebra.TensorProduct.cancelBaseChange B B' B' (B' ⊗[B] A) A).trans
          (Algebra.TensorProduct.assoc B B B' B' A A)).toAlgHom := by
  let := baseChange B' hB
  ext a
  · simp [Algebra.TensorProduct.one_def]
  · simp [Algebra.TensorProduct.one_def]

/-- As a function, the Galois map of `B' ⊗[B] A` over `B'` is `B' ⊗[B] β` between the canonical
isomorphisms, where `β` is the Galois map of `A` over `B`. -/
private theorem coe_galoisMap_baseChange (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A) :
    letI := baseChange B' hB
    ⇑(galoisMap B' (algebraMap_mem_coinvariants_baseChange hB)) =
      (Algebra.TensorProduct.assoc R B B' B' A H).symm ∘
        LinearMap.lTensor B' ((galoisMap B hB).restrictScalars B).toLinearMap ∘
          (Algebra.TensorProduct.cancelBaseChange B B' B' (B' ⊗[B] A) A).trans
            (Algebra.TensorProduct.assoc B B B' B' A A) := by
  let := baseChange B' hB
  have hmap : ⇑(Algebra.TensorProduct.map (AlgHom.id B' B') ((galoisMap B hB).restrictScalars B)) =
      LinearMap.lTensor B' ((galoisMap B hB).restrictScalars B).toLinearMap := by
    funext x
    induction x with
    | tmul b' y => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  funext x
  have h := AlgHom.congr_fun (assoc_comp_galoisMap_baseChange B' hB) x
  simp only [AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, AlgHom.coe_restrictScalars',
    Function.comp_apply, hmap] at h
  simp only [Function.comp_apply, ← h, AlgEquiv.symm_apply_apply]

/-- Base change preserves surjectivity of the Galois map. -/
theorem galoisMap_baseChange_surjective (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A)
    (h : Function.Surjective (galoisMap B hB)) :
    letI := baseChange B' hB
    Function.Surjective (galoisMap B' (algebraMap_mem_coinvariants_baseChange hB)) := by
  let := baseChange B' hB
  rw [coe_galoisMap_baseChange, EquivLike.comp_surjective, EquivLike.surjective_comp]
  exact LinearMap.lTensor_surjective B' (by simpa using h)

/-- Flat base change preserves injectivity of the Galois map. -/
theorem galoisMap_baseChange_injective [Module.Flat B B']
    (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A)
    (h : Function.Injective (galoisMap B hB)) :
    letI := baseChange B' hB
    Function.Injective (galoisMap B' (algebraMap_mem_coinvariants_baseChange hB)) := by
  let := baseChange B' hB
  rw [coe_galoisMap_baseChange, EquivLike.comp_injective, EquivLike.injective_comp]
  exact Module.Flat.lTensor_preserves_injective_linearMap _ (by simpa using h)

/-- **Base change of a Hopf–Galois extension.** Base change preserves bijectivity of the Galois
map: if `Spec A × Spec H ⟶ Spec A ×_{Spec B} Spec A` is an isomorphism, so is its base change
along any `Spec B' ⟶ Spec B`. -/
theorem galoisMap_baseChange_bijective (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A)
    (h : Function.Bijective (galoisMap B hB)) :
    letI := baseChange B' hB
    Function.Bijective (galoisMap B' (algebraMap_mem_coinvariants_baseChange hB)) := by
  let := baseChange B' hB
  rw [coe_galoisMap_baseChange, EquivLike.comp_bijective, EquivLike.bijective_comp]
  exact (LinearEquiv.ofBijective (((galoisMap B hB).restrictScalars B).toLinearMap)
    (by simpa using h)).lTensor B' |>.bijective

/-- **A point of a torsor trivializes its pullback.** Let `B` act by coinvariants on the comodule
algebra `A`, and let the Galois map of `A` be bijective. For a commutative `B`-algebra `A'` and an
algebra map `f : A → A'` over `B`, the orbit map `a ↦ ∑ f(a₀) ⊗ a₁` exhibits `A' ⊗[R] H` as the base
change of `A` along `B → A'`. Geometrically, a point `f` of `X = Spec A` with values in
`Y' = Spec A'` gives the isomorphism `Y' × G ≅ Y' ×_Y X`, `(y, g) ↦ (y, f(y) g)`. -/
theorem isBaseChange_map_comp_coactAlgHomOver {A' : Type z} [CommSemiring A'] [Algebra R A']
    [Algebra B A'] [IsScalarTower R B A'] {hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A}
    (hβ : Function.Bijective (galoisMap B hB)) (f : A →ₐ[B] A') :
    IsBaseChange A' ((Algebra.TensorProduct.map f (AlgHom.id R H)).comp
      (coactAlgHomOver B hB)).toLinearMap := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower B A A' := .of_algebraMap_eq fun b ↦ (f.commutes b).symm
  have : IsScalarTower R A A' := .of_algebraMap_eq fun r ↦ ((f.restrictScalars R).commutes r).symm
  -- The base change along `f` of the Galois map of `A` is `a' ⊗ a ↦ a' • ∑ f(a₀) ⊗ a₁`.
  let β := LinearEquiv.ofBijective (galoisMap B hB).toLinearMap hβ
  have hβ' (a : A) : β (1 ⊗ₜ a) = Comodule.coact (R := R) (C := H) a :=
    (galoisMap_tmul _ 1 a).trans (one_mul _)
  refine .of_equiv ((TensorProduct.AlgebraTensorModule.cancelBaseChange B A A' A' A).symm ≪≫ₗ
    TensorProduct.AlgebraTensorModule.congr (.refl A' A') β ≪≫ₗ
    TensorProduct.AlgebraTensorModule.cancelBaseChange R A A' A' H) fun a ↦ ?_
  have hA : IsScalarTower.toAlgHom R A A' = f.restrictScalars R := by
    ext
    simp [RingHom.algebraMap_toAlgebra]
  have hcancel (z : A ⊗[R] H) :
      TensorProduct.AlgebraTensorModule.cancelBaseChange R A A' A' H (1 ⊗ₜ z) =
        Algebra.TensorProduct.map f (AlgHom.id R H) z := by
    rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul_eq_smul_rTensor, one_smul,
      AlgHom.rTensor_toLinearMap_apply, hA, Algebra.TensorProduct.map_restrictScalars_left_apply]
  simp [hβ', hcancel, -Algebra.TensorProduct.toLinearMap_map]

variable {B'} in
/-- If a homomorphism `φ : A → A'` of comodule algebras exhibits `A'` as the base change of `A`
along `B → B'`, then the equivalence `B' ⊗[B] A ≃ A'` intertwines the coactions. -/
theorem coact_algEquiv_of_isBaseChange {A' : Type z} [CommSemiring A'] [Algebra R A']
    [ComoduleAlgebra R H A'] [Algebra B A'] [IsScalarTower R B A'] [Algebra B' A']
    [IsScalarTower B B' A'] [IsScalarTower R B' A']
    (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A)
    (hB' : ∀ b : B', algebraMap B' A' b ∈ coinvariants R H A') (φ : A →ₐ[B] A')
    (hφ : ∀ a, Comodule.coact (R := R) (C := H) (φ a) =
      Algebra.TensorProduct.map (φ.restrictScalars R) (AlgHom.id R H)
        (Comodule.coact (R := R) (C := H) a)) (h : IsBaseChange B' φ.toLinearMap) (x : B' ⊗[B] A) :
    letI := baseChange B' hB
    Comodule.coact (R := R) (C := H) (h.algEquiv x) =
      Algebra.TensorProduct.map ((h.algEquiv : B' ⊗[B] A →ₐ[B'] A').restrictScalars R)
        (AlgHom.id R H) (Comodule.coact (R := R) (C := H) x) := by
  let := baseChange B' hB
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b a =>
    rw [IsBaseChange.algEquiv_tmul, Algebra.smul_def, ComoduleAlgebra.coact_mul,
      mem_coinvariants.mp (hB' b)]
    simp only [hφ, coact_baseChange, baseChangeCoact_tmul]
    induction Comodule.coact (R := R) (C := H) a with
    | add x y hx hy => simp only [map_add, mul_add, TensorProduct.tmul_add, hx, hy]
    | tmul x y => simp [Algebra.smul_def]

end Semiring

section Ring

variable {R : Type u} {H : Type v} {A : Type w} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]
  {B : Type x} [CommRing B] [Algebra R B] [Algebra B A] [IsScalarTower R B A]
  (B' : Type y) [CommRing B'] [Algebra R B'] [Algebra B B'] [IsScalarTower R B B']

variable [Module.FaithfullyFlat B B']

/-- **Faithfully flat descent of injectivity of the Galois map.** For faithfully flat `B'` over
`B`, the Galois map of `A` over `B` is injective if and only if that of `B' ⊗[B] A` over `B'`
is. -/
theorem galoisMap_baseChange_injective_iff
    (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A) :
    letI := baseChange B' hB
    Function.Injective (galoisMap B' (algebraMap_mem_coinvariants_baseChange hB)) ↔
      Function.Injective (galoisMap B hB) := by
  let := baseChange B' hB
  rw [coe_galoisMap_baseChange, EquivLike.comp_injective, EquivLike.injective_comp,
    Module.FaithfullyFlat.lTensor_injective_iff_injective, AlgHom.coe_toLinearMap,
    AlgHom.coe_restrictScalars']

/-- **Faithfully flat descent of surjectivity of the Galois map.** For faithfully flat `B'` over
`B`, the Galois map of `A` over `B` is surjective if and only if that of `B' ⊗[B] A` over `B'`
is. -/
theorem galoisMap_baseChange_surjective_iff
    (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A) :
    letI := baseChange B' hB
    Function.Surjective (galoisMap B' (algebraMap_mem_coinvariants_baseChange hB)) ↔
      Function.Surjective (galoisMap B hB) := by
  let := baseChange B' hB
  rw [coe_galoisMap_baseChange, EquivLike.comp_surjective, EquivLike.surjective_comp,
    Module.FaithfullyFlat.lTensor_surjective_iff_surjective, AlgHom.coe_toLinearMap,
    AlgHom.coe_restrictScalars']

/-- **Faithfully flat descent of the Galois property.** For faithfully flat `B'` over `B`, the
Galois map of `A` over `B` is bijective if and only if that of `B' ⊗[B] A` over `B'` is: the
isomorphism `Spec A × Spec H ≅ Spec A ×_{Spec B} Spec A` of a torsor can be checked after the
faithfully flat base change `Spec B' ⟶ Spec B`. -/
theorem galoisMap_baseChange_bijective_iff
    (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A) :
    letI := baseChange B' hB
    Function.Bijective (galoisMap B' (algebraMap_mem_coinvariants_baseChange hB)) ↔
      Function.Bijective (galoisMap B hB) := by
  let := baseChange B' hB
  rw [Function.Bijective, Function.Bijective, galoisMap_baseChange_injective_iff,
    galoisMap_baseChange_surjective_iff]

variable {B'} in
/-- **Descent of the Galois property along an arbitrary base change.** Let `B'` be faithfully flat
over `B` and let `φ : A → A'` be a homomorphism of comodule algebras that exhibits `A'` as the base
change of `A` along `B → B'`. The Galois map of `A'` over `B'` is bijective if and only if that of
`A` over `B` is. -/
theorem galoisMap_bijective_iff_of_isBaseChange {A' : Type z} [CommRing A'] [Algebra R A']
    [ComoduleAlgebra R H A'] [Algebra B A'] [IsScalarTower R B A'] [Algebra B' A']
    [IsScalarTower B B' A'] [IsScalarTower R B' A']
    (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A)
    (hB' : ∀ b : B', algebraMap B' A' b ∈ coinvariants R H A') (φ : A →ₐ[B] A')
    (hφ : ∀ a, Comodule.coact (R := R) (C := H) (φ a) =
      Algebra.TensorProduct.map (φ.restrictScalars R) (AlgHom.id R H)
        (Comodule.coact (R := R) (C := H) a)) (h : IsBaseChange B' φ.toLinearMap) :
    Function.Bijective (galoisMap B' hB') ↔ Function.Bijective (galoisMap B hB) := by
  let := baseChange B' hB
  let e : B' ⊗[B] A ≃ₐ[B'] A' := h.algEquiv
  rw [← galoisMap_baseChange_bijective_iff B' hB]
  have hc : Algebra.TensorProduct.congr (e.restrictScalars R) (AlgEquiv.refl : H ≃ₐ[R] H) ∘
      galoisMap B' (algebraMap_mem_coinvariants_baseChange hB) =
      galoisMap B' hB' ∘ Algebra.TensorProduct.congr e e :=
    funext fun t ↦ map_galoisMap _ hB' (e : B' ⊗[B] A →ₐ[B'] A')
      (coact_algEquiv_of_isBaseChange hB hB' φ hφ h) t
  rw [← EquivLike.bijective_comp (Algebra.TensorProduct.congr e e), ← hc,
    EquivLike.comp_bijective]
end Ring

end TauCeti.ComoduleAlgebra
