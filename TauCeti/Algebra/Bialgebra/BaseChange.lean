/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.BaseChange
public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import Mathlib.RingTheory.Ideal.Maps
public import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.Algebra.Algebra.Hom
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Base change of bialgebras

Scalar extension preserves the bialgebra operations. Algebra homomorphisms between scalar
extensions preserve the counit and comultiplication exactly when their restrictions to the
original algebras do, with the scalar factors multiplied for the comultiplication.

For a tower of commutative semirings `k → L → K` and a `k`-bialgebra `H`, extending `H` to `L`
and then to `K` agrees with extending it to `K` in one step. This file upgrades the algebra
equivalence `TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv` to a bialgebra equivalence

```text
K ⊗[L] (L ⊗[k] H) ≃ₐc[K] K ⊗[k] H.
```

When `H` is commutative, contravariantly this is the statement that the geometric fibre of the
affine monoid scheme represented by `H` — an affine group scheme when `H` is moreover a Hopf
algebra — may be computed through an intermediate field: it is what lets a group split by a finite
Galois extension be recognised over an algebraic closure.

## Main declarations

* `TensorProduct.comulAlgHom_baseChange`: the comultiplication on a scalar extension.
* `AlgHom.map_comp_comulAlgHom_baseChange`: comultiplication on a scalar extension followed by
  the scalar extensions of two algebra maps.
* `AlgHom.map_comp_comulAlgHom_baseChange_iff`: test preservation of comultiplication on the
  original algebra.
* `AlgHom.counitAlgHom_comp_baseChange_iff`: test preservation of the counit on the original
  algebra.
* `BialgHom.ext_one_tmul`: a bialgebra morphism out of a scalar extension is determined by its
  restriction to the original bialgebra.
* `BialgHom.coe_tensorProduct_map_id`: the scalar extension of a bialgebra morphism is
  that of the underlying linear map.
* `BialgEquiv.baseChange`: the base change `A ⊗[R] H ≃ₐc[A] A ⊗[R] G` of a bialgebra equivalence
  `H ≃ₐc[R] G`.

* `TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv`: the tower comparison as a
  bialgebra equivalence.
* `TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv_tmul`: its value on nested pure
  tensors.
* `TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv_symm_tmul`: the value of its
  inverse on pure tensors.
* `TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv_naturality`: the comparison is
  natural in the bialgebra.
* `TensorProduct.baseChangeTowerBialgEquiv_symm_map`: its inverse is natural in the outer ring.
* `TauCeti.Bialgebra.TensorProduct.comap_baseChangeTowerBialgEquiv_map_tensorProductMap`: the
  comparison identifies the extensions of an ideal of `L ⊗[k] H` to the two sides.
* `BialgHom.ofBaseChange`: an algebra map `H →ₐ[R] G` into a flat bialgebra is a bialgebra map
  as soon as its scalar extension along an injective map `R → T` is one.
* `BialgHom.existsUnique_one_tmul_eq_of_adjoin_eq_top`: a bialgebra map between scalar extensions
  along an injective map `R → T` descends to `R`, uniquely, as soon as it carries generators of the
  source into the target over `R`.

## References

* This formalization is adapted from the sibling comparison
  `TauCeti.Bialgebra.TensorProduct.baseChangeTensorBialgEquiv` between base change and tensor
  products.
-/

public section

open scoped TensorProduct

open Algebra.TensorProduct (map)
open TauCeti.Algebra (mulBaseChange)
open TauCeti.Algebra.TensorProduct (baseChangeTensorAlgEquiv baseChangeTensorAlgEquiv_toLinearEquiv)

section ScalarExtension

variable {R T H G : Type*} [CommSemiring R] [CommSemiring T] [Algebra R T]
  [Semiring H] [Semiring G] [_root_.Bialgebra R H] [_root_.Bialgebra R G]

/-- The comultiplication on a scalar extension is the extended comultiplication followed by
the distribution of scalar extension over the tensor product. -/
theorem _root_.TensorProduct.comulAlgHom_baseChange (z : T ⊗[R] G) :
    Bialgebra.comulAlgHom T (T ⊗[R] G) z =
      TensorProduct.AlgebraTensorModule.distribBaseChange R T G G
        (map (AlgHom.id R T) (Bialgebra.comulAlgHom R G) z) := by
  rw [Bialgebra.comulAlgHom_apply, TauCeti.Coalgebra.baseChange_comul, LinearMap.comp_apply]
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul a x => simp

/-- Comultiplication on a scalar extension followed by the scalar extensions of two algebra maps
`f` and `g` out of the bialgebra is the scalar extension of comultiplication followed by `f` and
`g`, up to the distribution of scalar extension over the tensor product. -/
theorem _root_.AlgHom.map_comp_comulAlgHom_baseChange {A B : Type*} [Semiring A] [Algebra R A]
    [Semiring B] [Algebra R B] (f : H →ₐ[R] A) (g : H →ₐ[R] B) :
    (map (map (.id T T) f) (map (.id T T) g)).comp (Bialgebra.comulAlgHom T (T ⊗[R] H)) =
      (baseChangeTensorAlgEquiv R T A B).toAlgHom.comp
        (map (.id T T) ((map f g).comp (Bialgebra.comulAlgHom R H))) := by
  have hmap : (map (map (.id T T) f) (map (.id T T) g)).comp
      (baseChangeTensorAlgEquiv R T H H).toAlgHom =
        (baseChangeTensorAlgEquiv R T A B).toAlgHom.comp (map (.id T T) (map f g)) := by
    ext <;> simp
  ext h
  simpa [TensorProduct.comulAlgHom_baseChange, ← baseChangeTensorAlgEquiv_toLinearEquiv,
    -Bialgebra.comulAlgHom_apply] using AlgHom.congr_fun hmap (1 ⊗ₜ Bialgebra.comulAlgHom R H h)

/-- An algebra homomorphism between scalar extensions preserves comultiplication if and only
if its restriction to the original algebra does, after multiplying the scalar factors. -/
theorem _root_.AlgHom.map_comp_comulAlgHom_baseChange_iff (F : T ⊗[R] H →ₐ[T] T ⊗[R] G) :
    (map F F).comp (Bialgebra.comulAlgHom T (T ⊗[R] H)) =
        (Bialgebra.comulAlgHom T (T ⊗[R] G)).comp F ↔
      ((mulBaseChange R T G G).restrictScalars R).comp ((map ((AlgHom.liftEquiv R T H _).symm F)
          ((AlgHom.liftEquiv R T H _).symm F)).comp (Bialgebra.comulAlgHom R H)) =
        (map (AlgHom.id R T) (Bialgebra.comulAlgHom R G)).comp
          ((AlgHom.liftEquiv R T H _).symm F) := by
  set f := (AlgHom.liftEquiv R T H (T ⊗[R] G)).symm F
  have key (y : H ⊗[R] H) :
      map F F (TensorProduct.AlgebraTensorModule.distribBaseChange R T H H (1 ⊗ₜ y)) =
        TensorProduct.AlgebraTensorModule.distribBaseChange R T G G
          (mulBaseChange R T G G (map f f y)) := by
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy']
    | tmul x y =>
      rw [Algebra.TensorProduct.map_tmul,
        TensorProduct.mulBaseChange_tmul_eq_distribBaseChange_symm, LinearEquiv.apply_symm_apply]
      simp [f]
  -- both sides are determined by their values on `1 ⊗ h`, computed by `key` and
  -- `comulAlgHom_baseChange`
  rw [← (AlgHom.liftEquiv R T H _).symm.injective.eq_iff, AlgHom.ext_iff, AlgHom.ext_iff]
  refine forall_congr' fun h ↦ ?_
  simp only [AlgHom.liftEquiv_symm_apply, AlgHom.comp_apply, TensorProduct.comulAlgHom_baseChange]
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, key,
    (TensorProduct.AlgebraTensorModule.distribBaseChange R T G G).injective.eq_iff]
  simp only [f, AlgHom.liftEquiv_symm_apply, AlgHom.restrictScalars_apply]

/-- An algebra homomorphism between scalar extensions preserves the counit if and only if
its restriction to the original algebra does. -/
theorem _root_.AlgHom.counitAlgHom_comp_baseChange_iff (F : T ⊗[R] H →ₐ[T] T ⊗[R] G) :
    (Bialgebra.counitAlgHom T (T ⊗[R] G)).comp F =
        Bialgebra.counitAlgHom T (T ⊗[R] H) ↔
      ((Bialgebra.counitAlgHom T (T ⊗[R] G)).restrictScalars R).comp
          ((AlgHom.liftEquiv R T H _).symm F) =
        (Algebra.ofId R T).comp (Bialgebra.counitAlgHom R H) := by
  rw [← (AlgHom.liftEquiv R T H T).symm.injective.eq_iff, AlgHom.ext_iff, AlgHom.ext_iff]
  simp [Algebra.algebraMap_eq_smul_one]

/-- Two morphisms of bialgebras out of a scalar extension `T ⊗[R] H` are equal if they agree on the
elements `1 ⊗ h`. -/
theorem _root_.BialgHom.ext_one_tmul {B : Type*} [Semiring B] [_root_.Bialgebra T B]
    {f f' : T ⊗[R] H →ₐc[T] B} (h : ∀ x : H, f (1 ⊗ₜ x) = f' (1 ⊗ₜ x)) : f = f' :=
  BialgHom.coe_toAlgHom_injective <| AlgHom.toLinearMap_injective <| LinearMap.ext_one_tmul h

end ScalarExtension

section Descent

variable {R T H G : Type*} [CommSemiring R] [CommSemiring T] [Algebra R T]
  [Semiring H] [Semiring G] [_root_.Bialgebra R H] [_root_.Bialgebra R G] [Module.Flat R G]

/-- **Bialgebra morphisms descend along an injective scalar extension.** An algebra homomorphism
`f : H →ₐ[R] G` into a flat bialgebra is a bialgebra homomorphism when, for an injective
`R → T`, some bialgebra homomorphism `T ⊗[R] H →ₐc[T] T ⊗[R] G` sends `1 ⊗ h` to `1 ⊗ f h`.

Its underlying algebra homomorphism is `f` (`BialgHom.toAlgHom_ofBaseChange`). -/
noncomputable def _root_.BialgHom.ofBaseChange (hT : Function.Injective (algebraMap R T))
    (f : H →ₐ[R] G) (F : T ⊗[R] H →ₐc[T] T ⊗[R] G) (hF : ∀ h, F (1 ⊗ₜ h) = 1 ⊗ₜ f h) :
    H →ₐc[R] G :=
  BialgHom.ofAlgHom f
    (AlgHom.ext fun h ↦ hT <| by
      have hε := congrArg (Coalgebra.counit (R := T)) (hF h)
      rw [CoalgHomClass.counit_comp_apply] at hε
      simpa [TensorProduct.counit_tmul, Algebra.algebraMap_eq_smul_one] using hε.symm)
    (AlgHom.ext fun h ↦ by
      -- Compare both sides after `G ⊗ G ↪ T ⊗ (G ⊗ G) ≃ (T ⊗ G) ⊗[T] (T ⊗ G)`.
      let e := TensorProduct.AlgebraTensorModule.distribBaseChange R T G G
      apply Algebra.TensorProduct.includeRight_injective (A := T) (B := G ⊗[R] G) hT
      apply e.injective
      have hmap (y : H ⊗[R] H) :
          e (1 ⊗ₜ Algebra.TensorProduct.map f f y) =
            Algebra.TensorProduct.map F.toAlgHom F.toAlgHom
              (TensorProduct.AlgebraTensorModule.distribBaseChange R T H H (1 ⊗ₜ y)) := by
        induction y using TensorProduct.inductionOn with
        | add y y' hy hy' => simp only [map_add, TensorProduct.tmul_add, hy, hy']
        | tmul a b => simp [e, hF]
      have hcomul := DFunLike.congr_fun (BialgHom.map_comp_comulAlgHom F) (1 ⊗ₜ h)
      simp only [AlgHom.comp_apply, TensorProduct.comulAlgHom_baseChange,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, BialgHom.coe_toAlgHom, hF] at hcomul
      simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
        Algebra.TensorProduct.includeRight_apply, hmap]
      rw [← Bialgebra.comulAlgHom_apply, ← Bialgebra.comulAlgHom_apply]
      exact hcomul)

/-- The bialgebra homomorphism obtained by descent has the original underlying algebra
homomorphism. -/
@[simp]
theorem _root_.BialgHom.toAlgHom_ofBaseChange (hT : Function.Injective (algebraMap R T))
    (f : H →ₐ[R] G) (F : T ⊗[R] H →ₐc[T] T ⊗[R] G) (hF : ∀ h, F (1 ⊗ₜ h) = 1 ⊗ₜ f h) :
    (BialgHom.ofBaseChange hT f F hF : H →ₐ[R] G) = f :=
  (rfl)

/-- The bialgebra homomorphism obtained by descent applies the original algebra
homomorphism. -/
@[simp]
theorem _root_.BialgHom.ofBaseChange_apply (hT : Function.Injective (algebraMap R T))
    (f : H →ₐ[R] G) (F : T ⊗[R] H →ₐc[T] T ⊗[R] G) (hF : ∀ h, F (1 ⊗ₜ h) = 1 ⊗ₜ f h) (h : H) :
    BialgHom.ofBaseChange hT f F hF h = f h :=
  (rfl)

/-- **Descent of bialgebra morphisms is tested on generators.** Let `R → T` be injective and `G` a
flat bialgebra over `R`. A bialgebra homomorphism `F : T ⊗[R] H →ₐc[T] T ⊗[R] G` that sends `1 ⊗ h`
into the image of `G`, for `h` in a generating family of `H`, is the scalar extension of a unique
bialgebra homomorphism `H →ₐc[R] G`. -/
theorem _root_.BialgHom.existsUnique_one_tmul_eq_of_adjoin_eq_top
    (hT : Function.Injective (algebraMap R T)) {s : Set H} (hs : Algebra.adjoin R s = ⊤)
    (F : T ⊗[R] H →ₐc[T] T ⊗[R] G) (hF : ∀ h ∈ s, ∃ g : G, F (1 ⊗ₜ h) = 1 ⊗ₜ g) :
    ∃! f : H →ₐc[R] G, ∀ h, F (1 ⊗ₜ h) = 1 ⊗ₜ f h := by
  have hinj : Function.Injective (Algebra.TensorProduct.includeRight : G →ₐ[R] T ⊗[R] G) :=
    Algebra.TensorProduct.includeRight_injective hT
  let x : H →ₐ[R] T ⊗[R] G :=
    ((F : T ⊗[R] H →ₐ[T] T ⊗[R] G).restrictScalars R).comp Algebra.TensorProduct.includeRight
  obtain ⟨f, hf⟩ : x ∈ Set.range fun f : H →ₐ[R] G ↦ Algebra.TensorProduct.includeRight.comp f := by
    rw [AlgHom.range_comp_left_eq_of_adjoin_eq_top _ hinj (a := ((↑) : s → H)) (by simpa using hs)]
    exact fun h ↦ (hF h h.property).imp fun g hg ↦ by simpa [x] using hg.symm
  have hf' (h : H) : F (1 ⊗ₜ h) = 1 ⊗ₜ f h := by simpa [x] using (DFunLike.congr_fun hf h).symm
  exact ⟨.ofBaseChange hT f F hf', fun h ↦ by simpa using hf' h, fun f' hf₁ ↦
    BialgHom.ext fun h ↦ hinj <| by simpa using (hf₁ h).symm.trans (hf' h)⟩

end Descent

/-- The scalar extension of a bialgebra morphism is, as a function, the scalar extension of the
underlying linear map. -/
theorem BialgHom.coe_tensorProduct_map_id {R A H G : Type*} [CommSemiring R]
    [CommSemiring A] [Algebra R A] [Semiring H] [Semiring G] [_root_.Bialgebra R H]
    [_root_.Bialgebra R G] (f : H →ₐc[R] G) :
    ⇑(_root_.Bialgebra.TensorProduct.map (BialgHom.id A A) f) =
      ⇑((f : H →ₗ[R] G).baseChange A) := by
  have hf : (f : H →ₐ[R] G).toLinearMap = (f : H →ₗ[R] G) := BialgHom.toAlgHom_toLinearMap f
  rw [← BialgHom.coe_toAlgHom, _root_.Bialgebra.TensorProduct.map_toAlgHom, BialgHom.id_toAlgHom,
    AlgHom.coe_tensorProduct_map_id, hf]

namespace BialgEquiv

variable {R A H G : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [Semiring H] [Semiring G] [_root_.Bialgebra R H] [_root_.Bialgebra R G]

private theorem coe_tensorProduct_map (e : H ≃ₐc[R] G) :
    ⇑(Bialgebra.TensorProduct.map (BialgHom.id A A) e.toBialgHom) =
      ⇑(e.toLinearEquiv.baseChange R A H G) := by
  rw [BialgHom.coe_tensorProduct_map_id, ← LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_baseChange]
  -- The linear maps underlying `e.toBialgHom` and `e.toLinearEquiv` agree by definition.
  rfl

variable (A) in
/-- **Base change of a bialgebra equivalence.** An equivalence `e : H ≃ₐc[R] G` of bialgebras over
`R` induces an equivalence `A ⊗[R] H ≃ₐc[A] A ⊗[R] G` of bialgebras over a commutative `R`-algebra
`A`, whose underlying map is the base change of `e` as a linear equivalence
(`BialgEquiv.coe_baseChange`). -/
noncomputable def baseChange (e : H ≃ₐc[R] G) : A ⊗[R] H ≃ₐc[A] A ⊗[R] G :=
  BialgEquiv.ofBijective (Bialgebra.TensorProduct.map (BialgHom.id A A) e.toBialgHom) <| by
    rw [coe_tensorProduct_map]
    exact (e.toLinearEquiv.baseChange R A H G).bijective

/-- On bialgebra morphisms, scalar extension tensors the given map with the identity. -/
@[simp]
theorem toBialgHom_baseChange (e : H ≃ₐc[R] G) :
    (e.baseChange A).toBialgHom = Bialgebra.TensorProduct.map (BialgHom.id A A) e.toBialgHom :=
  (rfl)

/-- The base change of a bialgebra equivalence on pure tensors. -/
@[simp]
theorem baseChange_tmul (e : H ≃ₐc[R] G) (a : A) (h : H) :
    e.baseChange A (a ⊗ₜ h) = a ⊗ₜ e h :=
  (rfl)

/-- The base change of a bialgebra equivalence is the base change of the underlying linear
equivalence. -/
theorem coe_baseChange (e : H ≃ₐc[R] G) :
    ⇑(e.baseChange A) = ⇑(e.toLinearEquiv.baseChange R A H G) := by
  rw [baseChange, coe_ofBijective, coe_tensorProduct_map]

end BialgEquiv

namespace TauCeti.Bialgebra.TensorProduct

section Tower

variable (k : Type*) (L : Type*) (H : Type*) (K : Type*)
variable [CommSemiring k] [CommSemiring L] [Algebra k L] [CommSemiring K]
variable [Algebra k K] [Algebra L K] [IsScalarTower k L K]
variable [Semiring H] [_root_.Bialgebra k H]

/-- The tower comparisons of coalgebras and of algebras are the same map. -/
private theorem _root_.TensorProduct.cancelBaseChange_apply_eq_baseChangeTowerAlgEquiv
    (x : K ⊗[L] (L ⊗[k] H)) :
    Coalgebra.TensorProduct.cancelBaseChange k L K K H x =
      TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv k L H K x :=
  LinearEquiv.congr_fun ((Coalgebra.TensorProduct.cancelBaseChange_toLinearEquiv k L K K H).trans
    (TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv_toLinearEquiv k L H K).symm) x

/-- **Base change of bialgebras composes in stages.** For a tower `k → L → K`, extending a
`k`-bialgebra `H` to `L` and then to `K` is extending it to `K` in one step.

The underlying algebra equivalence is
`TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv`, and the underlying coalgebra equivalence is
`Coalgebra.TensorProduct.cancelBaseChange`. -/
noncomputable def baseChangeTowerBialgEquiv :
    K ⊗[L] (L ⊗[k] H) ≃ₐc[K] K ⊗[k] H :=
  { Coalgebra.TensorProduct.cancelBaseChange k L K K H with
    map_mul' x y := by
      have h := _root_.TensorProduct.cancelBaseChange_apply_eq_baseChangeTowerAlgEquiv k L H K
      exact (h _).trans ((map_mul _ x y).trans (congrArg₂ _ (h x) (h y)).symm) }

-- This is not `@[simp]`: the `simp` lemmas on values are stated for the equivalence of bialgebras.
/-- The coalgebra equivalence underlying the scalar-extension tower comparison. -/
theorem baseChangeTowerBialgEquiv_toCoalgEquiv :
    (baseChangeTowerBialgEquiv k L H K).toCoalgEquiv =
      Coalgebra.TensorProduct.cancelBaseChange k L K K H :=
  (rfl)

/-- The algebra equivalence underlying the scalar-extension tower comparison. -/
@[simp]
theorem baseChangeTowerBialgEquiv_toAlgEquiv :
    (baseChangeTowerBialgEquiv k L H K).toAlgEquiv =
      TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv k L H K :=
  -- By definition, the map of the left-hand side is `Coalgebra.TensorProduct.cancelBaseChange`.
  AlgEquiv.ext (_root_.TensorProduct.cancelBaseChange_apply_eq_baseChangeTowerAlgEquiv k L H K)

/-- On a nested pure tensor, the tower comparison absorbs the intermediate scalar. -/
@[simp]
theorem baseChangeTowerBialgEquiv_tmul (s : K) (l : L) (h : H) :
    baseChangeTowerBialgEquiv k L H K (s ⊗ₜ[L] (l ⊗ₜ[k] h)) = (l • s) ⊗ₜ[k] h := by
  rw [← BialgEquiv.coe_toAlgEquiv, baseChangeTowerBialgEquiv_toAlgEquiv]
  exact TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv_tmul k L H K s l h

/-- On a tensor with unit scalar, the tower comparison extends the intermediate coefficients. -/
@[simp]
theorem _root_.TensorProduct.baseChangeTowerBialgEquiv_one_tmul (x : L ⊗[k] H) :
    baseChangeTowerBialgEquiv k L H K (1 ⊗ₜ[L] x) =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom k L K) (AlgHom.id k H) x := by
  induction x using _root_.TensorProduct.inductionOn with
  | add x y hx hy => simp only [_root_.TensorProduct.tmul_add, map_add, hx, hy]
  | tmul a b => simp [Algebra.smul_def]

/-- The inverse tower comparison inserts the unit of the intermediate ring. -/
@[simp]
theorem baseChangeTowerBialgEquiv_symm_tmul (s : K) (h : H) :
    (baseChangeTowerBialgEquiv k L H K).symm (s ⊗ₜ[k] h) = s ⊗ₜ[L] (1 ⊗ₜ[k] h) := by
  apply EquivLike.injective (baseChangeTowerBialgEquiv k L H K)
  simp only [BialgEquiv.apply_symm_apply, baseChangeTowerBialgEquiv_tmul, one_smul]

/-- The pullback along the tower comparison of the extension of an ideal `𝔞` of `L ⊗[k] H` to
`K ⊗[k] H` is the extension of `𝔞` along `x ↦ 1 ⊗ x ∈ K ⊗[L] (L ⊗[k] H)`. -/
theorem comap_baseChangeTowerBialgEquiv_map_tensorProductMap (𝔞 : Ideal (L ⊗[k] H)) :
    (𝔞.map (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k L K) (AlgHom.id k H))).comap
        ((baseChangeTowerBialgEquiv k L H K).toBialgHom :
          K ⊗[L] (L ⊗[k] H) →+* K ⊗[k] H) =
      𝔞.map (Algebra.TensorProduct.includeRight : L ⊗[k] H →ₐ[L] K ⊗[L] (L ⊗[k] H)) := by
  let t : K ⊗[L] (L ⊗[k] H) →+* K ⊗[k] H := (baseChangeTowerBialgEquiv k L H K).toBialgHom
  have ht : Function.Bijective t := (baseChangeTowerBialgEquiv k L H K).bijective
  have hcomp : t.comp
      (Algebra.TensorProduct.includeRight : L ⊗[k] H →ₐ[L] K ⊗[L] (L ⊗[k] H)).toRingHom =
        (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k L K) (AlgHom.id k H)).toRingHom :=
    RingHom.ext fun x ↦ by simp [t]
  refine Eq.trans (congrArg (Ideal.comap _) ?_) (Ideal.comap_map_of_bijective _ ht)
  exact ((Ideal.map_map _ _).trans (congrArg (Ideal.map · 𝔞) hcomp)).symm

variable {k H} {H' : Type*} [Semiring H'] [_root_.Bialgebra k H'] in
/-- Extending a bialgebra map in stages commutes with the tower comparison. -/
theorem baseChangeTowerBialgEquiv_naturality (f : H →ₐc[k] H') :
    (baseChangeTowerBialgEquiv k L H' K).toBialgHom.comp
        (Bialgebra.TensorProduct.map (.id K K) (Bialgebra.TensorProduct.map (.id L L) f)) =
      (Bialgebra.TensorProduct.map (.id K K) f).comp
        (baseChangeTowerBialgEquiv k L H K).toBialgHom := by
  apply BialgHom.coe_toAlgHom_injective
  apply AlgHom.toLinearMap_injective
  simp only [BialgHom.comp_toAlgHom, AlgHom.comp_toLinearMap,
    Bialgebra.TensorProduct.map_toAlgHom, BialgHom.id_toAlgHom,
    AlgHom.toLinearMap_tensorProduct_map_id]
  have h := _root_.TensorProduct.AlgebraTensorModule.lTensor_comp_cancelBaseChange k L K
    (M := K) f.toAlgHom.toLinearMap
  simp only [← TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv_toLinearEquiv,
    ← baseChangeTowerBialgEquiv_toAlgEquiv] at h
  -- Restricting baseChange to its own scalars gives lTensor definitionally, and both
  -- projections of the tower equivalence give the same linear map.
  exact h.symm

/-- The inverse tower comparison is natural in the outer ring: for an `L`-algebra homomorphism
`f : K →ₐ[L] K'`, it intertwines the two scalar extensions along `f`. -/
theorem _root_.TensorProduct.baseChangeTowerBialgEquiv_symm_map {K' : Type*} [CommSemiring K']
    [Algebra k K'] [Algebra L K'] [IsScalarTower k L K'] (f : K →ₐ[L] K') (x : K ⊗[k] H) :
    (baseChangeTowerBialgEquiv k L H K').symm
        (Algebra.TensorProduct.map (f.restrictScalars k) (AlgHom.id k H) x) =
      Algebra.TensorProduct.map f (AlgHom.id L (L ⊗[k] H))
        ((baseChangeTowerBialgEquiv k L H K).symm x) := by
  induction x using _root_.TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s h => simp

end Tower

end TauCeti.Bialgebra.TensorProduct
