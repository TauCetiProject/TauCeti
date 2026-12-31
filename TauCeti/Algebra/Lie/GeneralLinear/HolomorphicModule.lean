/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.LowerBlockTriangular
public import TauCeti.Algebra.Lie.UniversalEnveloping.Induced.Complement
public import TauCeti.Algebra.Lie.UniversalEnveloping.Induced.FrobeniusReciprocity
import TauCeti.Algebra.Lie.UniversalEnveloping.Induced.BottomInjective

/-!
# The holomorphic modules of `gl (m ⊕ n)` induced from `𝔨`-modules

Let `𝔤 = gl (m ⊕ n) R` over a commutative ring `R`, with block diagonal subalgebra
`𝔨 = gl m × gl n`, upper right block subalgebra `𝔭⁺ = {[[0, X], [0, 0]]}`
(`TauCeti.upperRightBlockSubalgebra`), lower left block `𝔭⁻ = {[[0, 0], [C, 0]]}` and block lower
triangular subalgebra `𝔮 = 𝔨 ⊕ 𝔭⁻ = {[[A, 0], [C, D]]}` (`TauCeti.lowerBlockTriangularSubalgebra`).
A `𝔨`-module `W` is a `𝔮`-module on which `𝔭⁻` acts trivially, through the block diagonal part
`[[A, 0], [C, D]] ↦ (A, D)` (`TauCeti.lowerBlockTriangularToProd`). The **holomorphic module**
of `W` is the induced module

`D(W) = U(𝔤) ⊗_{U(𝔮)} W` (`TauCeti.HolomorphicModule R m n W`),

with `𝔤` acting by left multiplication, and `W` sits in it as `w ↦ 1 ⊗ w`
(`TauCeti.HolomorphicModule.of`). On this generating subspace the block diagonal `[[A, 0], [0, D]]`
acts as `(A, D)` acts on `W`, and `𝔭⁻` acts by zero.

For the unitary group `U(a, b)`, with `𝔤 = gl (a ⊕ b) ℂ`, `𝔨` the complexified Lie algebra of the
maximal compact subgroup `K = U(a) × U(b)` and `𝔭⁺` the holomorphic tangent space, these are the
generalized Verma modules `D(κ) = U(𝔤) ⊗_{U(𝔨 ⊕ 𝔭⁻)} W_κ∨` of Eischen–Harris–Li–Skinner, §4.4.1,
for `W` the dual `W_κ∨` of the irreducible `K`-type `W_κ` of highest weight `κ`. In the strongly
positive range they are the Harish-Chandra modules of holomorphic discrete series. Here `W` is an
arbitrary `𝔨`-module; nothing about highest weights or positivity is assumed. The one-dimensional
`W` on which `(A, D)` acts by `a tr A + b tr D` gives the scalar holomorphic module, which
`TauCeti.ScalarHolomorphicModule R m n a b` presents as a cyclic quotient of `U(𝔤)`
(`TauCeti.balancedExtensionEquivScalarHolomorphicModule` compares that quotient with the induced
module).

The two structural results are the universal property and the Poincaré–Birkhoff–Witt structure.

* A linear map `f : W → N` into a `𝔤`-module which is `𝔨`-equivariant and whose image is killed
  by `𝔭⁻` extends uniquely to a homomorphism of `𝔤`-modules `D(W) → N`
  (`TauCeti.HolomorphicModule.lift`,
  `TauCeti.HolomorphicModule.existsUnique_lieModuleHom_apply_of`); homomorphisms out of `D(W)`
  are determined on the generating subspace (`TauCeti.HolomorphicModule.hom_ext`). This is
  Frobenius reciprocity for the induction from `𝔮` to `𝔤`
  (`LieSubalgebra.balancedExtensionLieHomEquiv`).
* Since `𝔤 = 𝔭⁺ ⊕ 𝔮`, the map `y ⊗ w ↦ y · w` is an equivalence `U(𝔭⁺) ⊗ W ≃ D(W)` of
  `U(𝔭⁺)`-modules (`TauCeti.HolomorphicModule.tensorEquiv`), so `D(W)` is free over `U(𝔭⁺)` when
  `W` is free over `R`, and `W` embeds in `D(W)` (`TauCeti.HolomorphicModule.of_injective`).
  As `𝔭⁺` is abelian, `U(𝔭⁺)` is the polynomial ring on the entries of the upper right block.

## Main definitions

* `TauCeti.HolomorphicModule R m n W`: the induced module `D(W) = U(𝔤) ⊗_{U(𝔮)} W`.
* `TauCeti.HolomorphicModule.of`: the generating embedding `w ↦ 1 ⊗ w` of `W`.
* `TauCeti.HolomorphicModule.lift`: the homomorphism of `𝔤`-modules out of `D(W)` extending a
  `𝔨`-equivariant map killed by `𝔭⁻`.
* `TauCeti.HolomorphicModule.map`: the homomorphism `D(W) → D(W')` induced by a homomorphism of
  `𝔨`-modules `W → W'`.
* `TauCeti.HolomorphicModule.tensorEquiv`: the equivalence `U(𝔭⁺) ⊗ W ≃ D(W)`.

## Main results

* `TauCeti.HolomorphicModule.lie_of_of_mem`, `TauCeti.HolomorphicModule.lie_fromBlocks_of`:
  `[[A, 0], [C, D]]` acts on `of w` as `(A, D)` acts on `w`; in particular `𝔭⁻` kills the
  generating subspace (`TauCeti.HolomorphicModule.lie_fromBlocks_zero_zero_zero_of`).
* `TauCeti.HolomorphicModule.lieSpan_range_of`: the generating subspace generates `D(W)`.
* `TauCeti.HolomorphicModule.existsUnique_lieModuleHom_apply_of`: the universal property.
* `TauCeti.HolomorphicModule.of_injective`: `W` embeds in `D(W)`.

## References

* E. Eischen, M. Harris, J.-S. Li, C. Skinner, *p-adic L-functions for unitary groups*,
  Forum Math. Pi 8 (2020), §4.4.1, (88)–(91).
* A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
  Princeton University Press, 1986, §VI.4.
* J. Dixmier, *Enveloping Algebras*, §5.1.
-/

public section

open LieAlgebra LieModule Matrix TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R : Type*) [CommRing R] (m n : Type*) [Fintype m] [Fintype n] [DecidableEq m]
  [DecidableEq n] (W : Type*) [AddCommGroup W] [Module R W]
  [LieRingModule (Matrix m m R × Matrix n n R) W] [LieModule R (Matrix m m R × Matrix n n R) W]

local notation "𝔮" => lowerBlockTriangularSubalgebra R m n
local notation "U" => _root_.UniversalEnvelopingAlgebra R (Matrix (m ⊕ n) (m ⊕ n) R)
local notation "Φ" => RingHomClass.toRingHom
  (UniversalEnvelopingAlgebra.map R (LieSubalgebra.incl (lowerBlockTriangularSubalgebra R m n)))

/-! ## The inflation of a `𝔨`-module to `𝔮` -/

/-- `𝔮` acts on a `𝔨`-module through its block diagonal part, so `𝔭⁻` acts trivially. -/
@[instance_reducible]
private noncomputable def inflationLieRingModule : LieRingModule 𝔮 W :=
  LieRingModule.compLieHom W (lowerBlockTriangularToProd R m n)

attribute [local instance] inflationLieRingModule

private theorem inflationLieModule : LieModule R 𝔮 W :=
  LieModule.compLieHom W (lowerBlockTriangularToProd R m n)

attribute [local instance] inflationLieModule

/-- The `U(𝔮)`-module structure of the inflation of a `𝔨`-module. -/
@[instance_reducible]
private noncomputable def inflationModule : Module (_root_.UniversalEnvelopingAlgebra R 𝔮) W :=
  asModule R 𝔮 W

attribute [local instance] inflationModule

private theorem inflationIsScalarTower :
    IsScalarTower R (_root_.UniversalEnvelopingAlgebra R 𝔮) W :=
  isScalarTower_asModule R 𝔮 W

attribute [local instance] inflationIsScalarTower

omit [Module R W] [LieModule R (Matrix m m R × Matrix n n R) W] in
variable {R m n W} in
private theorem inflation_lie (x : 𝔮) (w : W) : ⁅x, w⁆ = ⁅lowerBlockTriangularToProd R m n x, w⁆ :=
  (rfl)

/-! ## The holomorphic module -/

/-- **The holomorphic module** `D(W) = U(𝔤) ⊗_{U(𝔮)} W` of a module `W` over `𝔨 = gl m × gl n`:
the `gl (m ⊕ n)`-module induced from `W`, regarded as a module over the block lower triangular
subalgebra `𝔮 = 𝔨 ⊕ 𝔭⁻` on which the lower left block `𝔭⁻` acts trivially. -/
def HolomorphicModule : Type _ :=
  BalancedExtension Φ W

namespace HolomorphicModule

open scoped BalancedExtension.LieAction

@[no_expose] noncomputable instance : AddCommGroup (HolomorphicModule R m n W) :=
  inferInstanceAs (AddCommGroup (BalancedExtension Φ W))

@[no_expose] noncomputable instance : Module U (HolomorphicModule R m n W) :=
  inferInstanceAs (Module U (BalancedExtension Φ W))

@[no_expose] noncomputable instance : Module R (HolomorphicModule R m n W) :=
  inferInstanceAs (Module R (BalancedExtension Φ W))

instance : IsScalarTower R U (HolomorphicModule R m n W) :=
  inferInstanceAs (IsScalarTower R U (BalancedExtension Φ W))

/-- The action of `U(A)` on the holomorphic module, for a Lie subalgebra `A` of `gl (m ⊕ n)`,
restricted along the inclusion `U(A) → U(𝔤)`. -/
@[no_expose] noncomputable instance (A : LieSubalgebra R (Matrix (m ⊕ n) (m ⊕ n) R)) :
    Module (_root_.UniversalEnvelopingAlgebra R A) (HolomorphicModule R m n W) :=
  inferInstanceAs (Module (_root_.UniversalEnvelopingAlgebra R A) (BalancedExtension Φ W))

/-- `U(A)` acts on the holomorphic module through the inclusion `U(A) → U(𝔤)`. -/
@[simp]
theorem smul_eq_map_incl_smul (A : LieSubalgebra R (Matrix (m ⊕ n) (m ⊕ n) R))
    (a : _root_.UniversalEnvelopingAlgebra R A) (x : HolomorphicModule R m n W) :
    a • x = UniversalEnvelopingAlgebra.map R A.incl a • x :=
  LieSubalgebra.smul_balancedExtension A a x

instance (A : LieSubalgebra R (Matrix (m ⊕ n) (m ⊕ n) R)) :
    IsScalarTower R (_root_.UniversalEnvelopingAlgebra R A) (HolomorphicModule R m n W) :=
  inferInstanceAs (IsScalarTower R (_root_.UniversalEnvelopingAlgebra R A) (BalancedExtension Φ W))

@[no_expose] noncomputable instance :
    LieRingModule (Matrix (m ⊕ n) (m ⊕ n) R) (HolomorphicModule R m n W) :=
  inferInstanceAs (LieRingModule (Matrix (m ⊕ n) (m ⊕ n) R) (BalancedExtension Φ W))

instance : LieModule R (Matrix (m ⊕ n) (m ⊕ n) R) (HolomorphicModule R m n W) :=
  inferInstanceAs (LieModule R (Matrix (m ⊕ n) (m ⊕ n) R) (BalancedExtension Φ W))

variable {R m n W}

/-- `gl (m ⊕ n)` acts on the holomorphic module through the canonical generators of `U(𝔤)`. -/
theorem ι_smul (x : Matrix (m ⊕ n) (m ⊕ n) R) (d : HolomorphicModule R m n W) :
    (_root_.UniversalEnvelopingAlgebra.ι R x : U) • d = ⁅x, d⁆ :=
  BalancedExtension.LieAction.ι_smul x d

-- `D(W)` is by definition the extension of scalars `U(𝔤) ⊗_{U(𝔮)} W`, and the instances above are
-- those of `BalancedExtension Φ W`. The private declarations below identify elements `u ⊗ w` and
-- homomorphisms out of `D(W)` with those of `BalancedExtension Φ W`; the proofs below that apply
-- the `BalancedExtension` API to `D(W)` rely on this definitional identification.

/-- The element `u ⊗ w` of `D(W) = U(𝔤) ⊗_{U(𝔮)} W`. -/
private noncomputable def tmul (u : U) (w : W) : HolomorphicModule R m n W :=
  BalancedExtension.tmul Φ u w

private theorem tmul_eq_balancedExtension_tmul (u : U) (w : W) :
    tmul (R := R) (m := m) (n := n) u w = BalancedExtension.tmul Φ u w :=
  (rfl)

private theorem smul_tmul (u u' : U) (w : W) : u • tmul u' w = tmul (u * u') w :=
  BalancedExtension.smul_tmul u u' w

/-- The homomorphisms of `𝔤`-modules out of `D(W)` are those out of `U(𝔤) ⊗_{U(𝔮)} W`. -/
private def homEquivBalancedExtension {N : Type*} [AddCommGroup N] [Module R N]
    [LieRingModule (Matrix (m ⊕ n) (m ⊕ n) R) N] :
    (HolomorphicModule R m n W →ₗ⁅R,Matrix (m ⊕ n) (m ⊕ n) R⁆ N) ≃
      (BalancedExtension Φ W →ₗ⁅R,Matrix (m ⊕ n) (m ⊕ n) R⁆ N) :=
  Equiv.refl _

private theorem homEquivBalancedExtension_symm_apply_tmul {N : Type*} [AddCommGroup N]
    [Module R N] [LieRingModule (Matrix (m ⊕ n) (m ⊕ n) R) N]
    (φ : BalancedExtension Φ W →ₗ⁅R,Matrix (m ⊕ n) (m ⊕ n) R⁆ N) (u : U) (w : W) :
    homEquivBalancedExtension.symm φ (tmul u w) = φ (BalancedExtension.tmul Φ u w) :=
  (rfl)

/-! ### The generating subspace -/

/-- The generating embedding as a homomorphism of `𝔮`-modules, from the inflation of `W`. -/
private noncomputable def ofLieHom :
    W →ₗ⁅R,𝔮⁆ HolomorphicModule R m n W :=
  (lowerBlockTriangularSubalgebra R m n).balancedExtensionLieHomEquiv (asModule_ι_smul R 𝔮 W)
    (homEquivBalancedExtension LieModuleHom.id)

private theorem ofLieHom_apply (w : W) : ofLieHom w = tmul (R := R) (m := m) (n := n) 1 w :=
  LieSubalgebra.balancedExtensionLieHomEquiv_apply _ _ w

variable (R m n W) in
/-- **The generating embedding** `w ↦ 1 ⊗ w` of `W` into its holomorphic module. It is injective
(`TauCeti.HolomorphicModule.of_injective`), `𝔨`-equivariant and killed by `𝔭⁻`
(`TauCeti.HolomorphicModule.lie_fromBlocks_of`), and its image generates
(`TauCeti.HolomorphicModule.lieSpan_range_of`). -/
noncomputable def of : W →ₗ[R] HolomorphicModule R m n W :=
  ofLieHom.toLinearMap

private theorem of_apply (w : W) : of R m n W w = ofLieHom w :=
  (rfl)

private theorem of_eq_tmul (w : W) : of R m n W w = tmul 1 w := by
  rw [of_apply, ofLieHom_apply]

/-- A block lower triangular matrix `x` acts on `of w` as its block diagonal part
`TauCeti.lowerBlockTriangularToProd R m n x ∈ gl m × gl n` acts on `w`. -/
theorem lie_of_of_mem (x : lowerBlockTriangularSubalgebra R m n) (w : W) :
    ⁅(x : Matrix (m ⊕ n) (m ⊕ n) R), of R m n W w⁆ =
      of R m n W ⁅lowerBlockTriangularToProd R m n x, w⁆ := by
  have h := ofLieHom.map_lie x w
  rw [inflation_lie, LieSubalgebra.coe_bracket_of_module] at h
  rw [of_apply, of_apply, h]

/-- **The action on the generating subspace.** The block lower triangular matrix
`[[A, 0], [C, D]]` acts on `of w` as `(A, D) ∈ gl m × gl n` acts on `w`. -/
@[simp]
theorem lie_fromBlocks_of (A : Matrix m m R) (C : Matrix n m R) (D : Matrix n n R) (w : W) :
    ⁅fromBlocks A 0 C D, of R m n W w⁆ = of R m n W ⁅(A, D), w⁆ := by
  rw [← lowerBlockTriangularToProd_fromBlocks A C D]
  exact lie_of_of_mem ⟨_, _⟩ w

/-- **`𝔭⁻` kills the generating subspace**: the lower left block `[[0, 0], [C, 0]]` acts on `of w`
by zero. -/
theorem lie_fromBlocks_zero_zero_zero_of (C : Matrix n m R) (w : W) :
    ⁅(fromBlocks 0 0 C 0 : Matrix (m ⊕ n) (m ⊕ n) R), of R m n W w⁆ = 0 := by
  rw [lie_fromBlocks_of, Prod.mk_zero_zero, zero_lie, map_zero]

/-- **The generating subspace generates the holomorphic module.** -/
theorem lieSpan_range_of :
    LieSubmodule.lieSpan R (Matrix (m ⊕ n) (m ⊕ n) R) (Set.range (of R m n W)) = ⊤ := by
  have h : Set.range (of R m n W) = Set.range fun w : W ↦ BalancedExtension.tmul Φ 1 w :=
    congrArg Set.range (funext fun w ↦ (of_eq_tmul w).trans (tmul_eq_balancedExtension_tmul 1 w))
  rw [h]
  -- The Lie module structure of `D(W)` is by definition that of `BalancedExtension Φ W`.
  exact BalancedExtension.LieAction.lieSpan_range_one_tmul_eq_top

/-! ### The universal property -/

section UniversalProperty

variable {N : Type*} [AddCommGroup N] [Module R N] [LieRingModule (Matrix (m ⊕ n) (m ⊕ n) R) N]
  [LieModule R (Matrix (m ⊕ n) (m ⊕ n) R) N]

omit [LieModule R (Matrix (m ⊕ n) (m ⊕ n) R) N] in
/-- **Homomorphisms out of the holomorphic module are determined on the generating subspace.** -/
@[ext]
theorem hom_ext {φ ψ : HolomorphicModule R m n W →ₗ⁅R,Matrix (m ⊕ n) (m ⊕ n) R⁆ N}
    (h : ∀ w, φ (of R m n W w) = ψ (of R m n W w)) : φ = ψ :=
  BalancedExtension.LieAction.hom_ext fun w ↦ by
    have hw := h w
    rw [of_eq_tmul, tmul_eq_balancedExtension_tmul] at hw
    exact hw

/-- A `𝔨`-equivariant linear map killed by `𝔭⁻` is `𝔮`-equivariant from the inflation. -/
private noncomputable def toLowerBlockTriangularHom (f : W →ₗ[R] N)
    (hk : ∀ (A : Matrix m m R) (D : Matrix n n R) (w : W),
      ⁅(fromBlocks A 0 0 D : Matrix (m ⊕ n) (m ⊕ n) R), f w⁆ = f ⁅(A, D), w⁆)
    (hp : ∀ (C : Matrix n m R) (w : W),
      ⁅(fromBlocks 0 0 C 0 : Matrix (m ⊕ n) (m ⊕ n) R), f w⁆ = 0) :
    W →ₗ⁅R,𝔮⁆ N where
  __ := f
  map_lie' {x w} := by
    obtain ⟨A, C, D, hx⟩ := mem_lowerBlockTriangularSubalgebra.mp x.property
    have hsplit : fromBlocks A 0 C D =
        (fromBlocks A 0 0 D + fromBlocks 0 0 C 0 : Matrix (m ⊕ n) (m ⊕ n) R) := by
      simp [fromBlocks_add]
    have hx' : x = ⟨fromBlocks A 0 C D, fromBlocks_mem_lowerBlockTriangularSubalgebra A C D⟩ :=
      Subtype.ext hx.symm
    subst hx'
    simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LieSubalgebra.coe_bracket_of_module,
      inflation_lie, lowerBlockTriangularToProd_fromBlocks]
    rw [hsplit, add_lie, hk, hp, add_zero]

omit [LieModule R (Matrix m m R × Matrix n n R) W] [LieModule R (Matrix (m ⊕ n) (m ⊕ n) R) N] in
private theorem toLowerBlockTriangularHom_apply (f : W →ₗ[R] N)
    (hk : ∀ (A : Matrix m m R) (D : Matrix n n R) (w : W),
      ⁅(fromBlocks A 0 0 D : Matrix (m ⊕ n) (m ⊕ n) R), f w⁆ = f ⁅(A, D), w⁆)
    (hp : ∀ (C : Matrix n m R) (w : W),
      ⁅(fromBlocks 0 0 C 0 : Matrix (m ⊕ n) (m ⊕ n) R), f w⁆ = 0) (w : W) :
    toLowerBlockTriangularHom f hk hp w = f w :=
  (rfl)

variable (f : W →ₗ[R] N)
  (hk : ∀ (A : Matrix m m R) (D : Matrix n n R) (w : W),
    ⁅(fromBlocks A 0 0 D : Matrix (m ⊕ n) (m ⊕ n) R), f w⁆ = f ⁅(A, D), w⁆)
  (hp : ∀ (C : Matrix n m R) (w : W),
    ⁅(fromBlocks 0 0 C 0 : Matrix (m ⊕ n) (m ⊕ n) R), f w⁆ = 0)

/-- **The universal property of the holomorphic module.** A linear map `f : W → N` into a
`gl (m ⊕ n)`-module which is `𝔨`-equivariant, `[[A, 0], [0, D]]` acting on `f w` as `(A, D)` acts
on `w`, and whose image is killed by `𝔭⁻` extends to the homomorphism of `gl (m ⊕ n)`-modules
`D(W) → N`, `u ⊗ w ↦ u · f w`. -/
noncomputable def lift : HolomorphicModule R m n W →ₗ⁅R,Matrix (m ⊕ n) (m ⊕ n) R⁆ N :=
  homEquivBalancedExtension.symm <|
    ((lowerBlockTriangularSubalgebra R m n).balancedExtensionLieHomEquiv
      (asModule_ι_smul R 𝔮 W)).symm (toLowerBlockTriangularHom f hk hp)

/-- The extension `lift f` restricts to `f` on the generating subspace. -/
@[simp]
theorem lift_of (w : W) : lift f hk hp (of R m n W w) = f w := by
  rw [of_eq_tmul, lift, homEquivBalancedExtension_symm_apply_tmul,
    LieSubalgebra.balancedExtensionLieHomEquiv_symm_apply_tmul, map_one, one_apply_eq_self,
    toLowerBlockTriangularHom_apply]

include hk hp in
/-- **The universal property, as unique existence**: a `𝔨`-equivariant linear map `f : W → N`
whose image is killed by `𝔭⁻` is the restriction of a unique homomorphism of
`gl (m ⊕ n)`-modules `D(W) → N` to the generating subspace. -/
theorem existsUnique_lieModuleHom_apply_of :
    ∃! φ : HolomorphicModule R m n W →ₗ⁅R,Matrix (m ⊕ n) (m ⊕ n) R⁆ N,
      ∀ w, φ (of R m n W w) = f w :=
  ⟨lift f hk hp, lift_of f hk hp, fun _ hφ ↦
    hom_ext fun w ↦ (hφ w).trans (lift_of f hk hp w).symm⟩

end UniversalProperty

/-! ### Functoriality -/

section Map

variable {W' W'' : Type*} [AddCommGroup W'] [Module R W']
  [LieRingModule (Matrix m m R × Matrix n n R) W'] [LieModule R (Matrix m m R × Matrix n n R) W']
  [AddCommGroup W''] [Module R W'']
  [LieRingModule (Matrix m m R × Matrix n n R) W''] [LieModule R (Matrix m m R × Matrix n n R) W'']

/-- The homomorphism `D(W) → D(W')`, `u ⊗ w ↦ u ⊗ g w`, induced by a homomorphism `g` of
`gl m × gl n`-modules. -/
noncomputable def map (g : W →ₗ⁅R,Matrix m m R × Matrix n n R⁆ W') :
    HolomorphicModule R m n W →ₗ⁅R,Matrix (m ⊕ n) (m ⊕ n) R⁆ HolomorphicModule R m n W' :=
  lift ((of R m n W').comp (g : W →ₗ[R] W')) (fun A D w ↦ by simp)
    (fun C w ↦ lie_fromBlocks_zero_zero_zero_of C (g w))

@[simp]
theorem map_of (g : W →ₗ⁅R,Matrix m m R × Matrix n n R⁆ W') (w : W) :
    map g (of R m n W w) = of R m n W' (g w) :=
  lift_of _ _ _ w

@[simp]
theorem map_id : map (LieModuleHom.id : W →ₗ⁅R,Matrix m m R × Matrix n n R⁆ W) = .id :=
  hom_ext fun w ↦ by simp

theorem map_comp (g : W →ₗ⁅R,Matrix m m R × Matrix n n R⁆ W')
    (g' : W' →ₗ⁅R,Matrix m m R × Matrix n n R⁆ W'') :
    map (g'.comp g) = (map g').comp (map g) :=
  hom_ext fun w ↦ by simp

end Map

/-! ### Freeness over `U(𝔭⁺)` -/

section PBW

local notation "Up" => _root_.UniversalEnvelopingAlgebra R (upperRightBlockSubalgebra R m n)

variable (R m n W) in
/-- **The holomorphic module is `U(𝔭⁺) ⊗ W`**: the map `y ⊗ w ↦ y · of w` is an equivalence of
`U(𝔭⁺)`-modules from `U(𝔭⁺) ⊗ W` to `D(W)`, where `U(𝔭⁺)` acts on `D(W)` through the map
`U(𝔭⁺) → U(𝔤)` induced by the inclusion of the upper right block subalgebra. This is the
Poincaré–Birkhoff–Witt theorem for the decomposition `𝔤 = 𝔭⁺ ⊕ 𝔮`. -/
noncomputable def tensorEquiv : Up ⊗[R] W ≃ₗ[Up] HolomorphicModule R m n W :=
  LieSubalgebra.tensorEquivBalancedExtension (upperRightBlockSubalgebra R m n)
    (lowerBlockTriangularSubalgebra R m n) W
    isCompl_upperRightBlockSubalgebra_lowerBlockTriangularSubalgebra

/-- The equivalence `U(𝔭⁺) ⊗ W ≃ D(W)` sends `y ⊗ w` to `y · of w`. -/
@[simp]
theorem tensorEquiv_tmul (y : Up) (w : W) :
    tensorEquiv R m n W (y ⊗ₜ w) =
      UniversalEnvelopingAlgebra.map R (upperRightBlockSubalgebra R m n).incl y • of R m n W w := by
  rw [of_eq_tmul, smul_tmul, mul_one, tmul_eq_balancedExtension_tmul]
  exact LieSubalgebra.tensorEquivBalancedExtension_tmul _ _ _ y w

/-- The inverse of `U(𝔭⁺) ⊗ W ≃ D(W)` sends `of w` to `1 ⊗ w`. -/
@[simp]
theorem tensorEquiv_symm_of (w : W) : (tensorEquiv R m n W).symm (of R m n W w) = 1 ⊗ₜ w := by
  rw [LinearEquiv.symm_apply_eq, tensorEquiv_tmul, map_one, one_smul]

/-- **The holomorphic module of a free module is free over `U(𝔭⁺)`.** -/
instance [Module.Free R W] : Module.Free Up (HolomorphicModule R m n W) :=
  LieSubalgebra.free_balancedExtension_of_isCompl _ _
    isCompl_upperRightBlockSubalgebra_lowerBlockTriangularSubalgebra

/-- **`W` embeds in its holomorphic module**: the generating embedding is injective. -/
theorem of_injective : Function.Injective (of R m n W) := fun w w' hw ↦ by
  rw [of_eq_tmul, of_eq_tmul, tmul_eq_balancedExtension_tmul, tmul_eq_balancedExtension_tmul] at hw
  -- The injectivity lemma asks for freeness of the complement `𝔭⁺` as a submodule.
  have : Module.Free R (upperRightBlockSubalgebra R m n).toSubmodule :=
    inferInstanceAs (Module.Free R (upperRightBlockSubalgebra R m n))
  exact LieSubalgebra.balancedExtension_one_tmul_injective _
    isCompl_upperRightBlockSubalgebra_lowerBlockTriangularSubalgebra hw

end PBW

end HolomorphicModule

end TauCeti
