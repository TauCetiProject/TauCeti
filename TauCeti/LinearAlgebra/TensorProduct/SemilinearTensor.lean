/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Action.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import TauCeti.Algebra.Algebra.SMulDistribClass
public import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
public import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# The diagonal action on a tensor product of semilinear modules

Let a monoid `G` act on a commutative semiring `L` by ring endomorphisms, and semilinearly on two
`L`-modules `D` and `D'`: `g • (a • x) = (g • a) • (g • x)` (Mathlib's
`SMulDistribClass G L D`). Then `G` acts on `D ⊗[L] D'` diagonally,
`g • (x ⊗ y) = (g • x) ⊗ (g • y)`, and this action is again semilinear. This is the tensor
product of semilinear representations, as in Fontaine's tensor categories of `(φ, N, G_K)`-modules
or of `B`-semilinear representations of a Galois group.

Mathlib's `D ⊗[L] D'` already carries an action of `G`, on the left factor only
(`TensorProduct.leftDistribMulAction`), defined when `G` acts `L`-linearly on `D`. When `G` acts
trivially on `L` both actions are defined and they differ, so the diagonal action lives on the
type synonym `TauCeti.SemilinearTensor L D D'` of `D ⊗[L] D'`, identified with it by the
linear equivalence `TauCeti.SemilinearTensor.equiv`.

## Main definitions

* `TauCeti.SemilinearTensor L D D'`: the tensor product `D ⊗[L] D'`, carrying the diagonal action
  of every monoid acting semilinearly on `D` and `D'`, with pure tensors
  `TauCeti.SemilinearTensor.tmul L x y`.
* `TauCeti.SemilinearTensor.equiv L D D' R`: the identification with `D ⊗[L] D'` as modules
  over `L`, or over any semiring `R` acting on the left factor, for instance an `L`-algebra `R = D`.
* `TauCeti.SemilinearTensor.oneTmul L M σ hσ` and
  `TauCeti.SemilinearTensor.liftBaseChange L g φ hg`: for an `L`-algebra `B` and an `L`-module `M`,
  the map `x ↦ 1 ⊗ x` into the extension of scalars `SemilinearTensor L B M`, and the map
  `b ⊗ x ↦ g b • φ x` out of it induced by a semilinear map `φ` and a ring homomorphism `g`
  extending the ring homomorphism of `φ`, unique by `TauCeti.SemilinearTensor.ext_baseChange`
  and characterized by `TauCeti.SemilinearTensor.eq_liftBaseChange_iff`.
* `TauCeti.SemilinearTensor.map f f'`: the tensor product of two `τ`-semilinear maps.
* `TauCeti.SemilinearTensor.comm`, `TauCeti.SemilinearTensor.lid`,
  `TauCeti.SemilinearTensor.rid`, `TauCeti.SemilinearTensor.assoc`: the symmetry, unitors and
  associator of `L`-modules on semilinear tensor products.
* `TauCeti.SemilinearTensor.equiv_comm` identifies this symmetry with the ordinary tensor swap.

## Main results

* `TauCeti.SemilinearTensor.ext_threefold`: semilinear maps on a left-associated triple
  tensor product agree if they agree on pure tensors.
* `TauCeti.SemilinearTensor.map_def`: the tensor of two semilinear maps with the same
  scalar endomorphism is the transport of `TensorProduct.map` along `equiv`.
* `TauCeti.SemilinearTensor.lid_def`, `TauCeti.SemilinearTensor.rid_def` and
  `TauCeti.SemilinearTensor.assoc_def` identify the linear maps of the unitors and associator
  with the transports of their ordinary counterparts.

* `TauCeti.SemilinearTensor.smul_tmul`: `g • (x ⊗ y) = (g • x) ⊗ (g • y)`, and the instance
  `TauCeti.SemilinearTensor.smulDistribClass_left`: the diagonal action is semilinear, over `L`
  and over any scalars `R` acting on the left factor on which `G` acts compatibly. For an
  `L`-algebra `D` this makes `SemilinearTensor L D D'` a semilinear `G`-module over `D`, the
  extension of scalars of `D'` along `L → D`.
* `TauCeti.SemilinearTensor.map_bijective`: the tensor product of bijective semilinear maps is
  bijective.
* `TauCeti.SemilinearTensor.map_smul`, `TauCeti.SemilinearTensor.comm_smul`,
  `TauCeti.SemilinearTensor.lid_smul`, `TauCeti.SemilinearTensor.rid_smul`,
  `TauCeti.SemilinearTensor.assoc_smul`: these maps commute with the diagonal actions.

## Implementation notes

The action of `g` is built directly from `TensorProduct.liftAddHom` and the elements `g • x`,
rather than from `TauCeti.SemilinearTensor.map`, which records the ring homomorphism
`MulSemiringAction.toRingHom G L g` in its type. For a submonoid `H` of `G`, the action of `H`
on `SemilinearTensor L D D'` by restriction and its diagonal action through the restricted
actions on `D` and `D'` are then equal up to reducible and instance unfolding (checked by an
`example` after the instances), so the two instances do not form a diamond.
`TauCeti.SemilinearTensor.smul_eq_map` recovers the description by `map`.

## References

* J.-M. Fontaine, *Représentations ℓ-adiques potentiellement semi-stables*, Astérisque 223
  (1994), 321–347, §4.2.
* L. A. Betts and J. Stix, *Galois sections and p-adic period mappings*, Definition 2.6 and §2.2.3.
-/

public section

open TensorProduct

namespace TauCeti

variable (L : Type*) [CommSemiring L] (D D' D'' : Type*) [AddCommMonoid D] [Module L D]
  [AddCommMonoid D'] [Module L D'] [AddCommMonoid D''] [Module L D'']

/-- The **semilinear tensor product** of two `L`-modules: a type synonym for `D ⊗[L] D'`, on
which every monoid `G` acting semilinearly on `D` and on `D'` acts diagonally,
`g • (x ⊗ y) = (g • x) ⊗ (g • y)` (`TauCeti.SemilinearTensor.smul_tmul`). It is identified with
`D ⊗[L] D'` by `TauCeti.SemilinearTensor.equiv`. -/
def SemilinearTensor : Type _ :=
  D ⊗[L] D'

namespace SemilinearTensor

instance : AddCommMonoid (SemilinearTensor L D D') :=
  inferInstanceAs (AddCommMonoid (D ⊗[L] D'))

instance : Module L (SemilinearTensor L D D') :=
  inferInstanceAs (Module L (D ⊗[L] D'))

instance {D D' : Type*} [AddCommGroup D] [Module L D] [AddCommGroup D'] [Module L D'] :
    AddCommGroup (SemilinearTensor L D D') :=
  inferInstanceAs (AddCommGroup (D ⊗[L] D'))

instance {R : Type*} [Semiring R] [Module R D] [SMulCommClass L R D] :
    Module R (SemilinearTensor L D D') :=
  inferInstanceAs (Module R (D ⊗[L] D'))

instance {R : Type*} [Semiring R] [SMul R L] [Module R D] [SMulCommClass L R D]
    [IsScalarTower R L D] : IsScalarTower R L (SemilinearTensor L D D') :=
  inferInstanceAs (IsScalarTower R L (D ⊗[L] D'))

/-- The identification of the semilinear tensor product with `D ⊗[L] D'`, as modules over `L`
(`R = L`) or over any semiring `R` acting on the left factor. -/
def equiv (R : Type*) [Semiring R] [Module R D] [SMulCommClass L R D] :
    SemilinearTensor L D D' ≃ₗ[R] D ⊗[L] D' :=
  LinearEquiv.refl R (D ⊗[L] D')

/-- The pure tensors of the semilinear tensor product, as an `L`-bilinear map. -/
def mk : D →ₗ[L] D' →ₗ[L] SemilinearTensor L D D' :=
  (TensorProduct.mk L D D').compr₂ (equiv L D D' L).symm.toLinearMap

variable {D D'}

/-- The **pure tensor** `x ⊗ y` in the semilinear tensor product. -/
def tmul (x : D) (y : D') : SemilinearTensor L D D' :=
  mk L D D' x y

@[simp]
theorem mk_apply (x : D) (y : D') : mk L D D' x y = tmul L x y :=
  (rfl)

@[simp]
theorem equiv_tmul {R : Type*} [Semiring R] [Module R D] [SMulCommClass L R D] (x : D)
    (y : D') : equiv L D D' R (tmul L x y) = x ⊗ₜ y :=
  (rfl)

@[simp]
theorem equiv_symm_tmul {R : Type*} [Semiring R] [Module R D] [SMulCommClass L R D] (x : D)
    (y : D') : (equiv L D D' R).symm (x ⊗ₜ y) = tmul L x y :=
  (rfl)

@[simp]
theorem add_tmul (x x' : D) (y : D') : tmul L (x + x') y = tmul L x y + tmul L x' y :=
  TensorProduct.add_tmul x x' y

@[simp]
theorem tmul_add (x : D) (y y' : D') : tmul L x (y + y') = tmul L x y + tmul L x y' :=
  TensorProduct.tmul_add x y y'

/-- A scalar acting on the left factor acts on a pure tensor through that factor. -/
@[simp]
theorem smul_tmul_left {R : Type*} [Semiring R] [Module R D] [SMulCommClass L R D] (r : R) (x : D)
    (y : D') : tmul L (r • x) y = r • tmul L x y :=
  (TensorProduct.smul_tmul' r x y).symm

@[simp]
theorem tmul_smul (a : L) (x : D) (y : D') : tmul L x (a • y) = a • tmul L x y :=
  TensorProduct.tmul_smul a x y

@[simp]
theorem zero_tmul (y : D') : tmul L (0 : D) y = 0 :=
  TensorProduct.zero_tmul D y

@[simp]
theorem tmul_zero (x : D) : tmul L x (0 : D') = 0 :=
  TensorProduct.tmul_zero D' x

/-- **Induction on pure tensors** in the semilinear tensor product. -/
@[elab_as_elim, induction_eliminator]
theorem induction_on {motive : SemilinearTensor L D D' → Prop} (z : SemilinearTensor L D D')
    (tmul : ∀ x y, motive (tmul L x y))
    (add : ∀ z z', motive z → motive z' → motive (z + z')) : motive z :=
  TensorProduct.inductionOn (motive := fun w ↦ motive ((equiv L D D' L).symm w))
    (equiv L D D' L z) tmul add

/-- Two semilinear maps out of a semilinear tensor product agree if they agree on pure tensors. -/
@[ext]
theorem ext {M : Type*} [AddCommMonoid M] {L₂ : Type*} [Semiring L₂] [Module L₂ M]
    {τ : L →+* L₂} {f f' : SemilinearTensor L D D' →ₛₗ[τ] M}
    (h : ∀ x y, f (tmul L x y) = f' (tmul L x y)) : f = f' :=
  LinearMap.ext fun z ↦ by
    induction z using induction_on with
    | tmul x y => exact h x y
    | add z z' hz hz' => simp [hz, hz']

variable {D''} in
/-- Two semilinear maps from a left-associated triple tensor product agree if they agree
on pure tensors. -/
theorem ext_threefold {M : Type*} [AddCommMonoid M] {L₂ : Type*} [Semiring L₂] [Module L₂ M]
    {τ : L →+* L₂} {f f' : SemilinearTensor L (SemilinearTensor L D D') D'' →ₛₗ[τ] M}
    (h : ∀ x y z, f (tmul L (tmul L x y) z) = f' (tmul L (tmul L x y) z)) : f = f' := by
  refine SemilinearTensor.ext L fun xy z ↦ ?_
  induction xy using induction_on with
  | tmul x y => exact h x y z
  | add a b ha hb => simp only [add_tmul, map_add, ha, hb]

section BaseChange

variable {B M : Type*} [Semiring B] [Algebra L B] [AddCommMonoid M] [Module L M]

/-- A pure tensor in an extension of scalars `SemilinearTensor L S M` is a multiple of one with
first factor `1`, as in Mathlib's `TensorProduct.tmul_eq_smul_one_tmul`. -/
theorem tmul_eq_smul_one_tmul {S : Type*} [Semiring S] [Module L S] [SMulCommClass L S S] (s : S)
    (x : M) : tmul L s x = s • tmul L 1 x :=
  TensorProduct.tmul_eq_smul_one_tmul s x

variable (M) in
/-- The pure tensors `x ↦ 1 ⊗ x` of an extension of scalars `SemilinearTensor L B M`: Tau Ceti's
`TensorProduct.mkSemilinear L B` on `B ⊗[L] M`, through `TauCeti.SemilinearTensor.equiv`, as a
semilinear map over any ring homomorphism `σ` equal to the structure map `L → B`. Taking `σ` as an
argument lets it be, for instance, the coercion of `IsScalarTower.toAlgHom k L B`, which equals
`algebraMap L B` only up to unfolding. -/
def oneTmul (σ : L →+* B) (hσ : σ = algebraMap L B) : M →ₛₗ[σ] SemilinearTensor L B M where
  toAddHom := ((equiv L B M B).symm.toLinearMap ∘ₛₗ TensorProduct.mkSemilinear L B).toAddHom
  map_smul' a x := hσ ▸
    ((equiv L B M B).symm.toLinearMap ∘ₛₗ TensorProduct.mkSemilinear L B).map_smulₛₗ a x

@[simp]
theorem oneTmul_apply (σ : L →+* B) (hσ : σ = algebraMap L B) (x : M) :
    oneTmul L M σ hσ x = tmul L 1 x := by
  simp [oneTmul]

variable {R E : Type*} [Semiring R] [AddCommMonoid E] [Module R E] {σ : L →+* R}

/-- The extension `b ⊗ x ↦ g b • φ x` of a `σ`-semilinear map `φ : M → E` to the extension of
scalars `SemilinearTensor L B M`, along a ring homomorphism `g : B → R` that restricts to `σ` on
`L`: Tau Ceti's `LinearMap.liftBaseChangeSemilinear` on `B ⊗[L] M`, through
`TauCeti.SemilinearTensor.equiv`. -/
def liftBaseChange (g : B →+* R) (φ : M →ₛₗ[σ] E) (hg : g.comp (algebraMap L B) = σ) :
    SemilinearTensor L B M →ₛₗ[g] E :=
  (LinearMap.liftBaseChangeSemilinear (σ := g)
      { toAddHom := φ.toAddHom, map_smul' := fun a x ↦ hg ▸ φ.map_smulₛₗ a x }) ∘ₛₗ
    (equiv L B M B).toLinearMap

@[simp]
theorem liftBaseChange_tmul (g : B →+* R) (φ : M →ₛₗ[σ] E) (hg : g.comp (algebraMap L B) = σ)
    (b : B) (x : M) : liftBaseChange L g φ hg (tmul L b x) = g b • φ x := by
  simp [liftBaseChange]

/-- **Uniqueness in the universal property of extension of scalars**: two semilinear maps out of
`SemilinearTensor L B M`, over the same ring homomorphism of `B`, agree if they agree on the pure
tensors `1 ⊗ x`. -/
theorem ext_baseChange {g : B →+* R} {φ ψ : SemilinearTensor L B M →ₛₗ[g] E}
    (h : ∀ x, φ (tmul L 1 x) = ψ (tmul L 1 x)) : φ = ψ := by
  have h' := LinearMap.ext_one_tmul (g₁ := φ ∘ₛₗ (equiv L B M B).symm.toLinearMap)
    (g₂ := ψ ∘ₛₗ (equiv L B M B).symm.toLinearMap) fun x ↦ by simpa using h x
  exact LinearMap.ext fun z ↦ by simpa using congr($h' (equiv L B M B z))

/-- A semilinear map out of `SemilinearTensor L B M` is the extension of scalars of its
restriction along `x ↦ 1 ⊗ x`. -/
theorem eq_liftBaseChange_iff {g : B →+* R} {φ : M →ₛₗ[σ] E} (hg : g.comp (algebraMap L B) = σ)
    {ψ : SemilinearTensor L B M →ₛₗ[g] E} :
    ψ = liftBaseChange L g φ hg ↔ ∀ x, ψ (tmul L 1 x) = φ x :=
  ⟨fun h x ↦ by simp [h], fun h ↦ ext_baseChange L fun x ↦ by simp [h]⟩

end BaseChange

section Map

variable {E E' : Type*} [AddCommMonoid E] [Module L E] [AddCommMonoid E'] [Module L E']
  {τ : L →+* L}

/-- The **tensor product** `f ⊗ f'` of two `τ`-semilinear maps, on semilinear tensor products. -/
def map (f : D →ₛₗ[τ] E) (f' : D' →ₛₗ[τ] E') :
    SemilinearTensor L D D' →ₛₗ[τ] SemilinearTensor L E E' :=
  (equiv L E E' L).symm.toLinearMap.comp
    ((TensorProduct.map f f').comp (equiv L D D' L).toLinearMap)

/-- The tensor of two maps with the same scalar endomorphism is the ordinary tensor map
transported along the canonical identifications. -/
-- Use this expansion explicitly to keep `map_tmul` and `map_comp` applicable.
theorem map_def (f : D →ₛₗ[τ] E) (f' : D' →ₛₗ[τ] E') :
    map L f f' = (equiv L E E' L).symm.toLinearMap.comp
      ((TensorProduct.map f f').comp (equiv L D D' L).toLinearMap) :=
  (rfl)

@[simp]
theorem map_tmul (f : D →ₛₗ[τ] E) (f' : D' →ₛₗ[τ] E') (x : D) (y : D') :
    map L f f' (tmul L x y) = tmul L (f x) (f' y) :=
  (rfl)

@[simp]
theorem map_id : map L (LinearMap.id : D →ₗ[L] D) (LinearMap.id : D' →ₗ[L] D') = LinearMap.id := by
  ext; rfl

theorem map_comp {F F' : Type*} [AddCommMonoid F] [Module L F] [AddCommMonoid F'] [Module L F']
    {τ' τ'' : L →+* L} [RingHomCompTriple τ τ' τ''] (f : D →ₛₗ[τ] E) (f' : D' →ₛₗ[τ] E')
    (g : E →ₛₗ[τ'] F) (g' : E' →ₛₗ[τ'] F') :
    map L (g.comp f) (g'.comp f') = (map L g g').comp (map L f f') := by
  ext; rfl

/-- The tensor product of two bijective semilinear maps along an invertible ring homomorphism is
bijective. -/
theorem map_bijective {τ' : L →+* L} [RingHomInvPair τ τ'] [RingHomInvPair τ' τ]
    {f : D →ₛₗ[τ] E} {f' : D' →ₛₗ[τ] E'} (hf : Function.Bijective f)
    (hf' : Function.Bijective f') : Function.Bijective (map L f f') := by
  have h : ⇑(map L f f') = (equiv L E E' L).symm ∘
      TensorProduct.congr (LinearEquiv.ofBijective f hf) (LinearEquiv.ofBijective f' hf') ∘
        equiv L D D' L := by
    rw [← LinearEquiv.coe_toLinearMap (TensorProduct.congr _ _), TensorProduct.toLinearMap_congr]
    rfl
  rw [h]
  exact (equiv L E E' L).symm.bijective.comp
    ((TensorProduct.congr _ _).bijective.comp (equiv L D D' L).bijective)

end Map

section Action

variable {G : Type*} [Monoid G] [MulSemiringAction G L] [DistribMulAction G D]
  [SMulDistribClass G L D] [DistribMulAction G D'] [SMulDistribClass G L D']

/-- The **diagonal action** `g • (x ⊗ y) = (g • x) ⊗ (g • y)` on the semilinear tensor
product. -/
instance : SMul G (SemilinearTensor L D D') where
  smul g z := (equiv L D D' L).symm <| TensorProduct.liftAddHom
    { toFun x :=
        { toFun y := (g • x) ⊗ₜ[L] (g • y)
          map_zero' := by rw [smul_zero, TensorProduct.tmul_zero]
          map_add' y y' := by rw [smul_add, TensorProduct.tmul_add] }
      map_zero' := by ext y; simp
      map_add' x x' := by ext y; simp [TensorProduct.add_tmul] }
    (fun a x y ↦ by simp [smul_distrib_smul, TensorProduct.smul_tmul]) (equiv L D D' L z)

/-- The action of `g` on the semilinear tensor product is the tensor product of the actions of
`g` on the factors. -/
theorem smul_eq_map (g : G) (z : SemilinearTensor L D D') :
    g • z =
      map L (DistribMulAction.toSemilinearMap L D g) (DistribMulAction.toSemilinearMap L D' g) z :=
  congrArg (equiv L D D' L).symm <| DFunLike.congr_fun (AddMonoidHom.ext fun w ↦ by
    induction w with
    | tmul x y => simp
    | add w w' hw hw' => rw [map_add, map_add, hw, hw'] :
    TensorProduct.liftAddHom _ _ = (TensorProduct.map (DistribMulAction.toSemilinearMap L D g)
      (DistribMulAction.toSemilinearMap L D' g)).toAddMonoidHom) (equiv L D D' L z)

@[simp]
theorem smul_tmul (g : G) (x : D) (y : D') : g • tmul L x y = tmul L (g • x) (g • y) :=
  (rfl)

/-- The diagonal action distributes over addition. This is `smul_add` once the `DistribMulAction`
instance below is available, and is used to construct that instance. -/
private theorem smul_add_aux (g : G) (z z' : SemilinearTensor L D D') :
    g • (z + z') = g • z + g • z' := by
  rw [smul_eq_map, map_add, ← smul_eq_map, ← smul_eq_map]

instance : DistribMulAction G (SemilinearTensor L D D') where
  one_smul z := by
    induction z with
    | tmul x y => simp
    | add z z' hz hz' => rw [smul_add_aux, hz, hz']
  mul_smul g h z := by
    induction z with
    | tmul x y => simp [mul_smul]
    | add z z' hz hz' => rw [smul_add_aux, smul_add_aux, smul_add_aux, hz, hz']
  smul_zero g := by rw [smul_eq_map, map_zero]
  smul_add g z z' := by exact smul_add_aux L g z z'

/-- The diagonal action is semilinear, over `L` (`R = L`) and more generally for scalars `R`
acting on the left factor, when `G` acts on `R` compatibly with its action on `D`. For an
`L`-algebra `D` with a compatible action of `G`, this makes `SemilinearTensor L D D'` a semilinear
`G`-module over `D`. -/
instance smulDistribClass_left {R : Type*} [Semiring R] [Module R D] [SMulCommClass L R D]
    [SMul G R] [SMulDistribClass G R D] : SMulDistribClass G R (SemilinearTensor L D D') where
  smul_distrib_smul g r z := by
    induction z using induction_on with
    | tmul x y => rw [← smul_tmul_left, smul_tmul, smul_tmul, smul_distrib_smul, smul_tmul_left]
    | add z z' hz hz' => simp only [smul_add, hz, hz']

/- For a submonoid `H` of `G`, the diagonal action of `H` through the restricted actions on `D` and
`D'` is the restriction of the diagonal action of `G`, up to reducible and instance unfolding, so
the two instances form no diamond. `TauCeti.PhiNGModule.map_evalOne_mem_homSubmodule` relies on
this. -/
example {S : Type*} [SetLike S G] [SubmonoidClass S G] (H : S) :
    (instDistribMulAction L : DistribMulAction H (SemilinearTensor L D D')) =
      Submonoid.instDistribMulActionSubtypeMem H := by
  with_reducible_and_instances rfl

variable [DistribMulAction G D''] [SMulDistribClass G L D'']

/-- The tensor product of two equivariant semilinear maps commutes with the diagonal actions. -/
theorem map_smul {E E' : Type*} [AddCommMonoid E] [Module L E] [AddCommMonoid E'] [Module L E']
    [DistribMulAction G E] [SMulDistribClass G L E] [DistribMulAction G E']
    [SMulDistribClass G L E'] {τ : L →+* L} {f : D →ₛₗ[τ] E}
    {f' : D' →ₛₗ[τ] E'} (hf : ∀ (g : G) x, f (g • x) = g • f x)
    (hf' : ∀ (g : G) y, f' (g • y) = g • f' y) (g : G) (z : SemilinearTensor L D D') :
    map L f f' (g • z) = g • map L f f' z := by
  induction z using induction_on with
  | tmul x y => simp [hf, hf']
  | add z z' hz hz' => simp only [smul_add, map_add, hz, hz']

end Action

section Iso

variable (D D')

/-- The **symmetry** `x ⊗ y ↦ y ⊗ x` of the semilinear tensor product. -/
def comm : SemilinearTensor L D D' ≃ₗ[L] SemilinearTensor L D' D :=
  (equiv L D D' L).trans ((TensorProduct.comm L D D').trans (equiv L D' D L).symm)

/-- The **left unitor** `a ⊗ x ↦ a • x` of the semilinear tensor product. -/
def lid : SemilinearTensor L L D ≃ₗ[L] D :=
  (equiv L L D L).trans (TensorProduct.lid L D)

/-- The **right unitor** `x ⊗ a ↦ a • x` of the semilinear tensor product. -/
def rid : SemilinearTensor L D L ≃ₗ[L] D :=
  (equiv L D L L).trans (TensorProduct.rid L D)

/-- The **associator** `(x ⊗ y) ⊗ z ↦ x ⊗ (y ⊗ z)` of the semilinear tensor product. -/
def assoc :
    SemilinearTensor L (SemilinearTensor L D D') D'' ≃ₗ[L]
      SemilinearTensor L D (SemilinearTensor L D' D'') :=
  (equiv L _ D'' L).trans <|
    (TensorProduct.congr (equiv L D D' L) (LinearEquiv.refl L D'')).trans <|
      (TensorProduct.assoc L D D' D'').trans <|
        (TensorProduct.congr (LinearEquiv.refl L D) (equiv L D' D'' L).symm).trans
          (equiv L D _ L).symm

-- These transport formulas expand the structural maps. Keep the pure tensor simp rules
-- in normal form until a comparison with ordinary tensor products is needed.
/-- The left unitor on underlying modules factors through the ordinary left unitor. -/
theorem lid_def :
    (lid L D).toLinearMap = (TensorProduct.lid L D).toLinearMap.comp
      (equiv L L D L).toLinearMap := (rfl)

/-- The right unitor on underlying modules factors through the ordinary right unitor. -/
theorem rid_def :
    (rid L D).toLinearMap = (TensorProduct.rid L D).toLinearMap.comp
      (equiv L D L L).toLinearMap := (rfl)

/-- The associator on underlying modules transports the ordinary associator along both
outer and inner tensor identifications. -/
theorem assoc_def :
    (assoc L D D' D'').toLinearMap =
      (equiv L D (SemilinearTensor L D' D'') L).symm.toLinearMap.comp
        ((TensorProduct.map (LinearMap.id : D →ₗ[L] D) (equiv L D' D'' L).symm.toLinearMap).comp
          ((TensorProduct.assoc L D D' D'').toLinearMap.comp
            ((TensorProduct.map (equiv L D D' L).toLinearMap (LinearMap.id : D'' →ₗ[L] D'')).comp
              (equiv L (SemilinearTensor L D D') D'' L).toLinearMap))) := (rfl)

variable {L D D' D''}

/-- The canonical identification with the ordinary tensor product intertwines the two swaps. -/
@[simp]
theorem equiv_comm (z : SemilinearTensor L D D') :
    equiv L D' D L (comm L D D' z) = TensorProduct.comm L D D' (equiv L D D' L z) :=
  (rfl)

@[simp]
theorem comm_tmul (x : D) (y : D') : comm L D D' (tmul L x y) = tmul L y x :=
  (rfl)

@[simp]
theorem lid_tmul (a : L) (x : D) : lid L D (tmul L a x) = a • x :=
  (rfl)

@[simp]
theorem rid_tmul (x : D) (a : L) : rid L D (tmul L x a) = a • x :=
  (rfl)

@[simp]
theorem assoc_tmul (x : D) (y : D') (z : D'') :
    assoc L D D' D'' (tmul L (tmul L x y) z) = tmul L x (tmul L y z) :=
  (rfl)

@[simp]
theorem comm_symm_tmul (x : D) (y : D') : (comm L D D').symm (tmul L y x) = tmul L x y :=
  (rfl)

@[simp]
theorem lid_symm_apply (x : D) : (lid L D).symm x = tmul L 1 x :=
  (rfl)

@[simp]
theorem rid_symm_apply (x : D) : (rid L D).symm x = tmul L x 1 :=
  (rfl)

@[simp]
theorem assoc_symm_tmul (x : D) (y : D') (z : D'') :
    (assoc L D D' D'').symm (tmul L x (tmul L y z)) = tmul L (tmul L x y) z :=
  (rfl)

variable {G : Type*} [Monoid G] [MulSemiringAction G L] [DistribMulAction G D]
  [SMulDistribClass G L D] [DistribMulAction G D'] [SMulDistribClass G L D']
  [DistribMulAction G D''] [SMulDistribClass G L D'']

/-- The symmetry commutes with the diagonal actions. -/
theorem comm_smul (g : G) (z : SemilinearTensor L D D') :
    comm L D D' (g • z) = g • comm L D D' z := by
  induction z using induction_on with
  | tmul x y => simp
  | add z z' hz hz' => simp only [smul_add, map_add, hz, hz']

/-- The left unitor commutes with the actions. -/
theorem lid_smul (g : G) (z : SemilinearTensor L L D) : lid L D (g • z) = g • lid L D z := by
  induction z using induction_on with
  | tmul a x => simp [smul_distrib_smul]
  | add z z' hz hz' => simp only [smul_add, map_add, hz, hz']

/-- The right unitor commutes with the actions. -/
theorem rid_smul (g : G) (z : SemilinearTensor L D L) : rid L D (g • z) = g • rid L D z := by
  induction z using induction_on with
  | tmul x a => simp [smul_distrib_smul]
  | add z z' hz hz' => simp only [smul_add, map_add, hz, hz']

/-- The associator commutes with the diagonal actions. -/
theorem assoc_smul (g : G) (w : SemilinearTensor L (SemilinearTensor L D D') D'') :
    assoc L D D' D'' (g • w) = g • assoc L D D' D'' w := by
  induction w using induction_on with
  | tmul u z =>
    induction u using induction_on with
    | tmul x y => simp
    | add u u' hu hu' => simp only [smul_add, add_tmul, map_add, hu, hu']
  | add w w' hw hw' => simp only [smul_add, map_add, hw, hw']

end Iso

end SemilinearTensor

end TauCeti
