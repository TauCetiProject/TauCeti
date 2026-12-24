/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Block
public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Ungraded.Matrix
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.LinearAlgebra.Multilinear.Comp.Split
import TauCeti.LinearAlgebra.Multilinear.Restrict

/-!
# Morphisms of ungraded `A∞` right modules

Let `M` and `M'` be ungraded `A∞` right modules (`TauCeti.UngradedAInfinityRightModule`) over an
algebra `A` with a linear map `d`, with operations `m_{n+1}` and `m'_{n+1}`. A **morphism**
`f : M → M'` is a family of maps `f_{n+1} : M ⊗ A^{⊗ n} → M'`, here
`map n : MultilinearMap (RingHom.id R) (Fin n → A) (M →ₗ[R] M')`, satisfying for every
`m` and `a₁, …, aₙ`

`∑_{i + j = n} f_{j+1}(m_{i+1}(m, a₁, …, aᵢ), aᵢ₊₁, …, aₙ)`
`  + ∑_{i + j = n} m'_{j+1}(f_{i+1}(m, a₁, …, aᵢ), aᵢ₊₁, …, aₙ)`
`  + ∑_l f_{n+1}(m, a₁, …, d aₗ, …, aₙ) + ∑_l f_n(m, a₁, …, aₗ aₗ₊₁, …, aₙ) = 0`

(`TauCeti.UngradedAInfinityRightModuleHom`). Over a ring of characteristic two these are the
relations of an `A∞` morphism, as in Lipshitz, Ozsváth and Thurston (§2.1): every Koszul sign
is `1`. Their length-zero case says that `f₁` is a chain map for `m₁` and `m'₁`. These are the
morphisms of type `A` modules of bordered Heegaard Floer homology, which induce chain maps of box
tensor products (`TauCeti.LowDimTopology.Bordered.TypeA.Hom`). Tau Ceti's morphisms of graded `A∞`
modules (`TauCeti.AInfinityRightModuleHom`) do not apply here, since the modules are ungraded; over
a DG algebra in characteristic two they forget to morphisms of this kind
(`TauCeti.AInfinityRightModuleHom.toUngradedAInfinityRightModuleHom`).

* **Mapping cones.** The relations of a morphism make the operations
  `(m, m') ↦ (m_{n+1}(m, a…), m'_{n+1}(m', a…) + f_{n+1}(m, a…))` on `M × M'` satisfy the `A∞`
  relations (`TauCeti.UngradedAInfinityRightModuleHom.cone`). This turns statements about
  morphisms into statements about modules: the box tensor differential of the cone squares to
  zero, and its off-diagonal component is the map induced by `f`. Conversely, the off-diagonal
  components of any module structure of this block triangular form, read through a linear
  equivalence with `M × M'`, form a morphism (`TauCeti.UngradedAInfinityRightModuleHom.ofCone`).
  This turns statements about modules into statements about morphisms.
* **Strict morphisms.** Over a ring of characteristic two, a linear map `L` commuting with all the
  operations is a morphism with `f₁ = L` and `f_{n+1} = 0` for `n ≥ 1`
  (`TauCeti.UngradedAInfinityRightModuleHom.ofLinearMap`). This gives the identity morphism
  (`TauCeti.UngradedAInfinityRightModuleHom.id`), and makes an `A`-linear chain map of differential
  right modules a morphism of the associated `A∞` modules
  (`TauCeti.IsUngradedDGRightModule.toUngradedAInfinityRightModuleHom`).
* **Sums and homotopies.** The relations are linear in the components
  (`TauCeti.UngradedAInfinityRightModuleHom.relation` packages the relation of length `n` of a
  family as a multilinear map, additive in the family by
  `TauCeti.UngradedAInfinityRightModuleHom.relation_add`), so morphisms add componentwise. A
  homotopy between morphisms `f` and `g` (`TauCeti.UngradedAInfinityRightModuleHom.Homotopy`) is
  a family `h_{n+1}` whose relation of every length sums to `f_{n+1} + g_{n+1}` instead of `0`.
  Over a ring of characteristic two it gives a morphism `(id, h)` from `M` into the mapping cone of
  `f + g` (`TauCeti.UngradedAInfinityRightModuleHom.Homotopy.toConeHom`); through this morphism
  homotopic morphisms induce homotopic maps of box tensor products
  (`TauCeti.LowDimTopology.Bordered.TypeA.Homotopy`).
* **Composition.** Over a ring of characteristic two, morphisms `f : M → M'` and `g : M' → M''`
  compose (`TauCeti.UngradedAInfinityRightModuleHom.comp`), with components
  `(g ∘ f)_{n+1}(m, a₁, …, aₙ) = ∑_{i + j = n} g_{j+1}(f_{i+1}(m, a₁, …, aᵢ), aᵢ₊₁, …, aₙ)`.
  The relation of length `n` of the composite is the sum of the relations of `f` of length `s`
  followed by `g`, and of the relations of `g` of length `n - s` applied to the output of `f`, for
  `s ≤ n`: the terms with an operation of `M'` between `f` and `g` occur in both families and
  cancel. Composition is associative, with the identity morphisms as units. A homotopy `H` between
  `f` and `g` composes with a morphism `l` on either side, with the same composite components: the
  relations of `l ∘ H` are those of `H` followed by `l`, whose defects `f + g` give the components
  of `l ∘ f` and `l ∘ g`, and those of `l` following `H`, which vanish
  (`TauCeti.UngradedAInfinityRightModuleHom.Homotopy.compRight` and
  `TauCeti.UngradedAInfinityRightModuleHom.Homotopy.compLeft`). Together with `trans`, these give
  the homotopies of composites of homotopy equivalences of type `A` modules.
* **Strict units.** A morphism is strictly unital for a family `ι` of elements of the algebra
  (`TauCeti.UngradedAInfinityRightModuleHom.IsStrictlyUnital`) when its components `f_{n+1}`,
  `n ≥ 1`, vanish on every input tuple containing some `ι s`, and likewise for homotopies
  (`TauCeti.UngradedAInfinityRightModuleHom.Homotopy.IsStrictlyUnital`). Strict morphisms, sums
  and composites of strictly unital morphisms are strictly unital, the mapping cone of a strictly
  unital morphism of strictly unital modules is a strictly unital module, a strictly unital
  homotopy gives a strictly unital morphism into a mapping cone, and a strictly unital homotopy
  composed with a strictly unital morphism is strictly unital. For strictly unital modules
  whose idempotents are cycles, the maps induced by strictly unital morphisms and homotopies
  preserve the box tensor products over the idempotents
  (`TauCeti.LowDimTopology.Bordered.TypeA.Invariance`).
* **Restriction.** If submodules `P ⊆ M` and `P' ⊆ M'` carry module structures whose operations
  are those of `M` and `M'`, such as the restricted modules
  (`TauCeti.UngradedAInfinityRightModule.restrict`), a morphism whose components send `P` into
  `P'` restricts to a morphism between them (`TauCeti.UngradedAInfinityRightModuleHom.restrict`),
  compatibly with identities and composites, and likewise for homotopies
  (`TauCeti.UngradedAInfinityRightModuleHom.Homotopy.restrict`), including homotopies out of a
  composite, read as homotopies out of the composite of the restrictions
  (`TauCeti.UngradedAInfinityRightModuleHom.Homotopy.restrictComp`). This is how the morphisms
  induced on box tensor products pass to the box tensor products over the idempotents
  (`TauCeti.LowDimTopology.Bordered.TypeAA.TensorHom`).

## Main definitions

* `TauCeti.UngradedAInfinityRightModuleHom`: a morphism of ungraded `A∞` right modules.
* `TauCeti.UngradedAInfinityRightModuleHom.cone`: its mapping cone.
* `TauCeti.UngradedAInfinityRightModuleHom.relation`: the left-hand side of the relation of length
  `n` of a family of components, as a multilinear map.
* `TauCeti.UngradedAInfinityRightModuleHom.compMap`: the composite of two families of components.
* `TauCeti.UngradedAInfinityRightModuleHom.ofCone`: the morphism given by the off-diagonal
  components of a block triangular module.
* `TauCeti.UngradedAInfinityRightModuleHom.ofLinearMap`: the strict morphism of a linear map
  commuting with the operations.
* `TauCeti.UngradedAInfinityRightModuleHom.id`: the identity morphism.
* `TauCeti.UngradedAInfinityRightModuleHom.Homotopy`: a homotopy between two morphisms, with
  `TauCeti.UngradedAInfinityRightModuleHom.Homotopy.refl`,
  `TauCeti.UngradedAInfinityRightModuleHom.Homotopy.symm` and
  `TauCeti.UngradedAInfinityRightModuleHom.Homotopy.trans` making homotopy an equivalence relation
  over a ring of characteristic two.
* `TauCeti.UngradedAInfinityRightModuleHom.Homotopy.ofEq`: the zero homotopy between equal
  morphisms.
* `TauCeti.UngradedAInfinityRightModuleHom.Homotopy.toConeHom`: a homotopy between `f` and `g` as
  a morphism into the mapping cone of `f + g`.
* `TauCeti.IsUngradedDGRightModule.toUngradedAInfinityRightModuleHom`: an `A`-linear chain map of
  differential modules as a morphism of `A∞` modules.
* `TauCeti.UngradedAInfinityRightModuleHom.comp`: the composite of two morphisms.
* `TauCeti.UngradedAInfinityRightModuleHom.Homotopy.compRight` and
  `TauCeti.UngradedAInfinityRightModuleHom.Homotopy.compLeft`: a homotopy postcomposed and
  precomposed with a morphism.
* `TauCeti.UngradedAInfinityRightModuleHom.IsStrictlyUnital` and
  `TauCeti.UngradedAInfinityRightModuleHom.Homotopy.IsStrictlyUnital`: strictly unital morphisms
  and homotopies.
* `TauCeti.UngradedAInfinityRightModuleHom.restrict` and
  `TauCeti.UngradedAInfinityRightModuleHom.Homotopy.restrict`: the restrictions of a morphism and
  of a homotopy to submodules preserved by the components.
* `TauCeti.UngradedAInfinityRightModuleHom.Homotopy.restrictComp`: the restriction of a homotopy
  out of a composite, as a homotopy out of the composite of the restrictions.

## Main results

* `TauCeti.UngradedAInfinityRightModuleHom.map_zero_comp_act_zero`: `f₁` is a chain map for `m₁`
  and `m'₁`, over a ring of characteristic two.
* `TauCeti.UngradedAInfinityRightModuleHom.cone_act_zero_eq_mappingCone`: the differential `m₁` of
  the mapping cone of `f` is the mapping cone of `f₁`.
* `TauCeti.UngradedAInfinityRightModuleHom.relation_compMap`: the Leibniz rule of the relation for
  the composite of two families.
* `TauCeti.UngradedAInfinityRightModuleHom.comp_map_apply`: the components of a composite.
* `TauCeti.UngradedAInfinityRightModuleHom.comp_id`,
  `TauCeti.UngradedAInfinityRightModuleHom.id_comp` and
  `TauCeti.UngradedAInfinityRightModuleHom.comp_assoc`: the identity and associativity laws.
* `TauCeti.UngradedAInfinityRightModuleHom.add_comp` and
  `TauCeti.UngradedAInfinityRightModuleHom.comp_add`: composition is additive in each argument.
* `TauCeti.UngradedAInfinityRightModuleHom.ofLinearMap_comp_ofLinearMap`: the composite of strict
  morphisms is strict.
* `TauCeti.UngradedAInfinityRightModuleHom.comp_map_eq_zero`: the components of a composite of
  morphisms with bounded components are bounded.
* `TauCeti.UngradedAInfinityRightModuleHom.Homotopy.compRight_map_apply` and
  `TauCeti.UngradedAInfinityRightModuleHom.Homotopy.compLeft_map_apply`: the components of a
  homotopy composed with a morphism.
* `TauCeti.UngradedAInfinityRightModuleHom.IsStrictlyUnital.comp` and
  `TauCeti.UngradedAInfinityRightModuleHom.IsStrictlyUnital.cone`: composites of strictly unital
  morphisms are strictly unital, and so are the mapping cones of strictly unital morphisms of
  strictly unital modules.
* `TauCeti.UngradedAInfinityRightModuleHom.Homotopy.IsStrictlyUnital.compRight` and
  `TauCeti.UngradedAInfinityRightModuleHom.Homotopy.IsStrictlyUnital.compLeft`: a strictly unital
  homotopy composed with a strictly unital morphism is strictly unital.
* `TauCeti.UngradedAInfinityRightModuleHom.restrict_id` and
  `TauCeti.UngradedAInfinityRightModuleHom.restrict_comp`: restriction preserves identities and
  composites.
* `TauCeti.UngradedAInfinityRightModuleHom.comp_map_mem`: the components of a composite preserve
  submodules preserved by those of its factors.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  §2.1 (morphisms of `A∞` modules over `𝔽₂`, their homotopies and strict unitality).
* B. Keller, *Introduction to A-infinity algebras and modules*, Homology Homotopy Appl. **3**
  (2001), 1–35, Section 4 (morphisms of `A∞` modules).
-/

public section

open Finset

namespace TauCeti

variable {R A M M' : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] {d : A →ₗ[R] A}

/-- A **morphism of ungraded `A∞` right modules** from `M` to `M'`. The component `map n` is
`f_{n+1} : M ⊗ A^{⊗ n} → M'`, and the components satisfy the relation of every length `n`: the
terms `f_{j+1}(m_{i+1}(m, …), …)` and `m'_{j+1}(f_{i+1}(m, …), …)` for `i + j = n`, the differential
terms `TauCeti.ungradedStasheffDiff` and the product terms `TauCeti.ungradedStasheffMul` of the
family `f` sum to zero. As for `TauCeti.UngradedAInfinityRightModule`, no sign appears: over a ring
of characteristic two these are the relations of an `A∞` morphism. -/
@[ext]
structure UngradedAInfinityRightModuleHom (Mm : UngradedAInfinityRightModule d M)
    (Mm' : UngradedAInfinityRightModule d M') where
  /-- The component `f_{n+1}`, with `n` algebra inputs. -/
  map : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M')
  /-- The relation of length `n`. -/
  stasheff (n : ℕ) (a : Fin n → A) (m : M) :
    ∑ k : Fin (n + 1), map (n - k) (fun l => a ⟨k + l, by have := l.isLt; omega⟩)
        (Mm.act k (fun l => a ⟨l, by have := l.isLt; have := k.isLt; omega⟩) m) +
      ∑ k : Fin (n + 1), Mm'.act (n - k) (fun l => a ⟨k + l, by have := l.isLt; omega⟩)
        (map k (fun l => a ⟨l, by have := l.isLt; have := k.isLt; omega⟩) m) +
      ungradedStasheffDiff map d n a m + ungradedStasheffMul map n a m = 0

namespace UngradedAInfinityRightModuleHom

variable {Mm : UngradedAInfinityRightModule d M} {Mm' : UngradedAInfinityRightModule d M'}
  (f : UngradedAInfinityRightModuleHom Mm Mm')

/-- **`f₁` is a chain map for `m₁` and `m'₁`.** Over a ring of characteristic two this is the
relation of length zero, `f₁ (m₁ m) + m'₁ (f₁ m) = 0`. -/
theorem map_zero_act_zero [CharP R 2] (a b : Fin 0 → A) (m : M) :
    f.map 0 a (Mm.act 0 b m) = Mm'.act 0 a (f.map 0 b m) := by
  have h := f.stasheff 0 a m
  rw [Fin.sum_univ_one, Fin.sum_univ_one] at h
  simp only [ungradedStasheffDiff_apply, Fin.sum_univ_zero, ungradedStasheffMul_zero_apply,
    add_zero] at h
  convert (add_eq_zero_iff_eq_of_charTwo R).mp h using 2
  · exact congrArg (f.map 0) (Subsingleton.elim _ _)
  · exact congrArg (fun c => Mm.act 0 c m) (Subsingleton.elim _ _)
  · exact congrArg (Mm'.act 0) (Subsingleton.elim _ _)
  · exact congrArg (fun c => f.map 0 c m) (Subsingleton.elim _ _)

/-- `f₁` is a chain map for `m₁` and `m'₁`, as an identity of linear maps, so it induces a map on
the homologies of `m₁` and `m'₁`. -/
theorem map_zero_comp_act_zero [CharP R 2] (a b : Fin 0 → A) :
    f.map 0 a ∘ₗ Mm.act 0 b = Mm'.act 0 a ∘ₗ f.map 0 b :=
  LinearMap.ext (f.map_zero_act_zero a b)

/-! ### The mapping cone -/

/-- The operations of the mapping cone of `f`:
`(m, m') ↦ (m_{n+1}(m, a…), m'_{n+1}(m', a…) + f_{n+1}(m, a…))`. -/
private noncomputable def coneAct (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M × M' →ₗ[R] M × M') where
  toFun a := (Mm.act n a).prodMap (Mm'.act n a) +
    LinearMap.inr R M M' ∘ₗ f.map n a ∘ₗ LinearMap.fst R M M'
  map_update_add' a i x y := by
    ext <;> simp [MultilinearMap.map_update_add]
  map_update_smul' a i c x := by
    ext <;> simp [MultilinearMap.map_update_smul]

private theorem coneAct_apply (n : ℕ) (a : Fin n → A) (p : M × M') :
    f.coneAct n a p = (Mm.act n a p.1, Mm'.act n a p.2 + f.map n a p.1) := by
  simp [coneAct]

private theorem stasheffComp_coneAct (n : ℕ) (a : Fin n → A) (p : M × M') :
    ungradedStasheffComp f.coneAct n a p =
      (ungradedStasheffComp Mm.act n a p.1, ungradedStasheffComp Mm'.act n a p.2 +
        (∑ k : Fin (n + 1), f.map (n - k) (fun l => a ⟨k + l, by have := l.isLt; omega⟩)
          (Mm.act k (fun l => a ⟨l, by have := l.isLt; have := k.isLt; omega⟩) p.1) +
        ∑ k : Fin (n + 1), Mm'.act (n - k) (fun l => a ⟨k + l, by have := l.isLt; omega⟩)
          (f.map k (fun l => a ⟨l, by have := l.isLt; have := k.isLt; omega⟩) p.1))) := by
  refine Prod.ext ?_ ?_ <;> simp only [ungradedStasheffComp_def, coneAct_apply, Prod.fst_sum,
    Prod.snd_sum, map_add, sum_add_distrib]
  abel

private theorem stasheffDiff_coneAct (n : ℕ) (a : Fin n → A) (p : M × M') :
    ungradedStasheffDiff f.coneAct d n a p =
      (ungradedStasheffDiff Mm.act d n a p.1,
        ungradedStasheffDiff Mm'.act d n a p.2 + ungradedStasheffDiff f.map d n a p.1) := by
  refine Prod.ext ?_ ?_ <;>
    simp [ungradedStasheffDiff_apply, coneAct_apply, Prod.fst_sum, Prod.snd_sum, sum_add_distrib]

private theorem stasheffMul_coneAct (n : ℕ) (a : Fin n → A) (p : M × M') :
    ungradedStasheffMul f.coneAct n a p =
      (ungradedStasheffMul Mm.act n a p.1,
        ungradedStasheffMul Mm'.act n a p.2 + ungradedStasheffMul f.map n a p.1) := by
  cases n with
  | zero => simp [Prod.zero_eq_mk]
  | succ n =>
    refine Prod.ext ?_ ?_ <;>
      simp [ungradedStasheffMul_succ_apply, coneAct_apply, Prod.fst_sum, Prod.snd_sum,
        sum_add_distrib]

/-- The **mapping cone** of a morphism `f : M → M'`: the `A∞` module on `M × M'` with operations
`(m, m') ↦ (m_{n+1}(m, a…), m'_{n+1}(m', a…) + f_{n+1}(m, a…))`. Its relation of length `n` is
the relation of `M` on the first component, and on the second the sum of the relations of `M'` and
of `f`. -/
noncomputable def cone : UngradedAInfinityRightModule d (M × M') where
  act := f.coneAct
  stasheff n a p := by
    rw [stasheffComp_coneAct, stasheffDiff_coneAct, stasheffMul_coneAct]
    refine Prod.ext (Mm.stasheff n a p.1) ?_
    simp only [Prod.snd_add, Prod.snd_zero]
    have h := congrArg₂ (· + ·) (Mm'.stasheff n a p.2) (f.stasheff n a p.1)
    rw [add_zero] at h
    rw [← h]
    abel

@[simp]
theorem cone_act_apply (n : ℕ) (a : Fin n → A) (p : M × M') :
    f.cone.act n a p = (Mm.act n a p.1, Mm'.act n a p.2 + f.map n a p.1) :=
  f.coneAct_apply n a p

/-- The operation `m_{n+1}` of the mapping cone vanishes when those of `M`, `M'` and `f` do. -/
theorem cone_act_eq_zero {n : ℕ} (h : Mm.act n = 0) (h' : Mm'.act n = 0) (hf : f.map n = 0) :
    f.cone.act n = 0 :=
  MultilinearMap.ext fun a => LinearMap.ext fun p => by simp [h, h', hf]

/-- **The differential `m₁` of the mapping cone is the mapping cone of `f₁`.** Over a ring of
characteristic two, `(m, m') ↦ (m₁ m, m'₁ m' + f₁ m)` is `LinearMap.mappingCone`, whose sign is
invisible. So the cone has acyclic `m₁` exactly when `f₁` induces a bijection on the homologies
of `m₁` and `m'₁` (`LinearMap.ker_le_range_mappingCone_iff`). -/
theorem cone_act_zero_eq_mappingCone [CharP R 2] (a : Fin 0 → A) :
    f.cone.act 0 a = LinearMap.mappingCone (Mm.act 0 a) (Mm'.act 0 a) (f.map 0 a) :=
  LinearMap.ext fun p => by simp [neg_eq_self_of_charTwo R, add_comm]

/-- **The matrix module of the mapping cone.** On row vectors `ψ : X → M × M'`, the operations of
the matrix module of the cone have first component the operations of the matrix module of `M` on
the first components of `ψ`, and second component those of the matrix module of `M'` on the second
components, plus the sum over the paths `x₀ → ⋯ → xₙ = z` of `f_{n+1}(ψ x₀, F₁ x₀ x₁, …)`. -/
theorem matrixAct_cone_apply (X : Type*) [Fintype X] [DecidableEq X] (n : ℕ)
    (F : Fin n → Matrix X X A) (ψ : X → M × M') (z : X) :
    f.cone.matrixAct X n F ψ z =
      (Mm.matrixAct X n F (fun x => (ψ x).1) z, Mm'.matrixAct X n F (fun x => (ψ x).2) z +
        ∑ x : Fin (n + 1) → X, if x (Fin.last n) = z then
          f.map n (fun l => F l (x l.castSucc) (x l.succ)) (ψ (x 0)).1 else 0) := by
  simp only [UngradedAInfinityRightModule.matrixAct_apply]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]
    exact sum_congr rfl fun x _ => by split_ifs <;> simp
  · rw [Prod.snd_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by split_ifs <;> simp

/-- On row vectors `x ↦ (φ x, 0)` with values in `M`, the second component of the operations of
the matrix module of the mapping cone is the sum over the paths `x₀ → ⋯ → xₙ = z` of
`f_{n+1}(φ x₀, F₁ x₀ x₁, …, Fₙ xₙ₋₁ xₙ)`. -/
theorem snd_matrixAct_cone_apply_inl (X : Type*) [Fintype X] [DecidableEq X] (n : ℕ)
    (F : Fin n → Matrix X X A) (φ : X → M) (z : X) :
    (f.cone.matrixAct X n F (fun x => (φ x, 0)) z).2 =
      ∑ x : Fin (n + 1) → X, if x (Fin.last n) = z then
        f.map n (fun l => F l (x l.castSucc) (x l.succ)) (φ (x 0)) else 0 := by
  have h0 : Mm'.matrixAct X n F (fun _ => 0) = 0 := map_zero _
  simp [matrixAct_cone_apply, h0]

/-! ### Morphisms from block triangular modules -/

section OfCone

variable {P : Type*} [AddCommGroup P] [Module R P]

/-- **A block triangular module gives a morphism.** Let `Cc` be an `A∞` module structure on `P`,
and let `e : P ≃ₗ[R] M × M'` carry its operations to the block triangular form
`(m, m') ↦ (m_{n+1}(m, a…), m'_{n+1}(m', a…) + g_{n+1}(m, a…))`. Then the family `g` of
off-diagonal components is a morphism from `M` to `M'`: its relation of length `n` is the second
component of the relation of `Cc` of length `n` at `e⁻¹ (m, 0)`. This is the converse of the mapping
cone `TauCeti.UngradedAInfinityRightModuleHom.cone`, whose operations have this form for `e` the
identity and `g` the components of a morphism. -/
def ofCone (Cc : UngradedAInfinityRightModule d P) (e : P ≃ₗ[R] M × M')
    (g : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M'))
    (hg : ∀ n a p, e (Cc.act n a p) =
      (Mm.act n a (e p).1, Mm'.act n a (e p).2 + g n a (e p).1)) :
    UngradedAInfinityRightModuleHom Mm Mm' where
  map := g
  stasheff n a m := by
    -- On the points `e⁻¹ (m, 0)` the operations of `Cc` read `(m_{n+1}(m, a…), g_{n+1}(m, a…))`.
    have hC (k : ℕ) (b : Fin k → A) (m : M) :
        e (Cc.act k b (e.symm (m, 0))) = (Mm.act k b m, g k b m) := by
      rw [hg, e.apply_symm_apply, map_zero, zero_add]
    have hcomp : (e (ungradedStasheffComp Cc.act n a (e.symm (m, 0)))).2 =
        ∑ k : Fin (n + 1), g (n - k) (fun l => a ⟨k + l, by have := l.isLt; omega⟩)
            (Mm.act k (fun l => a ⟨l, by have := l.isLt; have := k.isLt; omega⟩) m) +
          ∑ k : Fin (n + 1), Mm'.act (n - k) (fun l => a ⟨k + l, by have := l.isLt; omega⟩)
            (g k (fun l => a ⟨l, by have := l.isLt; have := k.isLt; omega⟩) m) := by
      rw [ungradedStasheffComp_def, map_sum, Prod.snd_sum, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [hg, hC]
      exact add_comm _ _
    have hdiff : (e (ungradedStasheffDiff Cc.act d n a (e.symm (m, 0)))).2 =
        ungradedStasheffDiff g d n a m := by
      rw [ungradedStasheffDiff_apply, ungradedStasheffDiff_apply, map_sum, Prod.snd_sum]
      simp only [hC]
    have hmul : (e (ungradedStasheffMul Cc.act n a (e.symm (m, 0)))).2 =
        ungradedStasheffMul g n a m := by
      cases n with
      | zero => simp
      | succ n =>
        rw [ungradedStasheffMul_succ_apply, ungradedStasheffMul_succ_apply, map_sum, Prod.snd_sum]
        simp only [hC]
    have h := congrArg (fun q => (e q).2) (Cc.stasheff n a (e.symm (m, 0)))
    simp only [map_add, Prod.snd_add, map_zero, Prod.snd_zero] at h
    rwa [hcomp, hdiff, hmul] at h

@[simp]
theorem ofCone_map (Cc : UngradedAInfinityRightModule d P) (e : P ≃ₗ[R] M × M')
    (g : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M'))
    (hg : ∀ n a p, e (Cc.act n a p) =
      (Mm.act n a (e p).1, Mm'.act n a (e p).2 + g n a (e p).1)) :
    (ofCone Cc e g hg).map = g :=
  (rfl)

end OfCone

/-! ### Strict morphisms -/

/-- The components of a strict morphism: `f₁ = L` and `f_{n+1} = 0` for `n ≥ 1`. -/
private noncomputable def strictMap (L : M →ₗ[R] M') :
    (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M')
  | 0 => MultilinearMap.constOfIsEmpty (RingHom.id R) _ L
  | _ + 1 => 0

private theorem strictMap_apply_of_eq_zero (L : M →ₗ[R] M') {n : ℕ} (hn : n = 0) (a : Fin n → A)
    (m : M) : strictMap L n a m = L m := by
  subst hn
  rfl

private theorem strictMap_eq_zero (L : M →ₗ[R] M') {n : ℕ} (hn : n ≠ 0) :
    strictMap (A := A) L n = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rfl

/-- Composing a family of maps after a strict morphism, in the composite terms of a relation,
leaves only the map of full arity applied after `L`. -/
private theorem sum_strictMap {N : Type*} [AddCommGroup N] [Module R N] (L : M →ₗ[R] M')
    (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M' →ₗ[R] N)) (n : ℕ)
    (a : Fin n → A) (m : M) :
    ∑ k : Fin (n + 1), φ (n - k) (fun l => a ⟨k + l, by have := l.isLt; omega⟩)
      (strictMap L k (fun l => a ⟨l, by have := l.isLt; have := k.isLt; omega⟩) m) =
        φ n a (L m) := by
  rw [sum_eq_single 0 (fun k _ hk => by
    rw [strictMap_eq_zero L (Fin.val_ne_zero_iff.mpr hk), zero_apply,
      LinearMap.zero_apply, map_zero]) (by simp)]
  rw [strictMap_apply_of_eq_zero L (Fin.val_zero (n + 1))]
  simp only [Fin.val_zero, zero_add, Fin.eta]
  -- The arity `n - 0` is `n` by definition.
  rfl

variable (Mm Mm') in
/-- A **strict morphism**: over a ring of characteristic two, a linear map `L` commuting with all
the operations, `L (m_{n+1}(m, a…)) = m'_{n+1}(L m, a…)`, is a morphism with `f₁ = L` and
`f_{n+1} = 0` for `n ≥ 1`. -/
noncomputable def ofLinearMap [CharP R 2] (L : M →ₗ[R] M')
    (hL : ∀ n a m, L (Mm.act n a m) = Mm'.act n a (L m)) :
    UngradedAInfinityRightModuleHom Mm Mm' where
  map := strictMap L
  stasheff n a m := by
    -- Only `f₁` contributes: to the first sum at `i = n`, and to the second at `i = 0`.
    have h₁ : ∑ k : Fin (n + 1), strictMap L (n - k) (fun l => a ⟨k + l, by have := l.isLt; omega⟩)
        (Mm.act k (fun l => a ⟨l, by have := l.isLt; have := k.isLt; omega⟩) m) =
          L (Mm.act n a m) := by
      rw [sum_eq_single (Fin.last n) (fun k _ hk => by
        rw [strictMap_eq_zero L (by have := Fin.val_lt_last hk; omega), zero_apply,
          LinearMap.zero_apply]) (by simp), strictMap_apply_of_eq_zero L (by simp)]
      rfl
    have h₂ := sum_strictMap L Mm'.act n a m
    have hdiff : ungradedStasheffDiff (strictMap L) d n a m = 0 := by
      cases n with
      | zero => simp [ungradedStasheffDiff_apply]
      | succ n => simp [ungradedStasheffDiff_apply, strictMap_eq_zero]
    have hmul : ungradedStasheffMul (strictMap L) n a m = 0 := by
      rcases n with _ | _ | n
      · simp
      · simp [ungradedStasheffMul_succ_apply]
      · simp [ungradedStasheffMul_succ_apply, strictMap_eq_zero]
    rw [h₁, h₂, hdiff, hmul, hL, add_zero, add_zero, add_self_eq_zero_of_charTwo R]

@[simp]
theorem ofLinearMap_map_zero [CharP R 2] (L : M →ₗ[R] M')
    (hL : ∀ n a m, L (Mm.act n a m) = Mm'.act n a (L m)) (a : Fin 0 → A) (m : M) :
    (ofLinearMap Mm Mm' L hL).map 0 a m = L m :=
  (rfl)

@[simp]
theorem ofLinearMap_map_add_one [CharP R 2] (L : M →ₗ[R] M')
    (hL : ∀ n a m, L (Mm.act n a m) = Mm'.act n a (L m)) (n : ℕ) :
    (ofLinearMap Mm Mm' L hL).map (n + 1) = 0 :=
  (rfl)

variable (Mm) in
/-- The **identity morphism** of an `A∞` module, over a ring of characteristic two: `f₁ = id` and
`f_{n+1} = 0` for `n ≥ 1`. -/
noncomputable def id [CharP R 2] : UngradedAInfinityRightModuleHom Mm Mm :=
  ofLinearMap Mm Mm LinearMap.id fun _ _ _ => rfl

/-- The identity morphism is the strict morphism of the identity map. -/
theorem id_eq_ofLinearMap [CharP R 2] : id Mm = ofLinearMap Mm Mm LinearMap.id fun _ _ _ => rfl :=
  (rfl)

@[simp]
theorem id_map_zero [CharP R 2] (a : Fin 0 → A) (m : M) : (id Mm).map 0 a m = m :=
  (rfl)

@[simp]
theorem id_map_add_one [CharP R 2] (n : ℕ) : (id Mm).map (n + 1) = 0 :=
  (rfl)

/-- The components of the identity morphism are those of the strict morphism with `f₁ = id`, by
the definition of `id` as `ofLinearMap Mm Mm LinearMap.id`. -/
private theorem id_map_eq_strictMap [CharP R 2] : (id Mm).map = strictMap LinearMap.id :=
  (rfl)

/-- The components of the identity morphism vanish in every positive arity. -/
theorem id_map_eq_zero [CharP R 2] {n : ℕ} (hn : n ≠ 0) : (id Mm).map n = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact id_map_add_one n

/-! ### Sums of morphisms -/

variable (Mm Mm') in
/-- The left-hand side of the relation of length `n` for a family of components `F`, as in the
field `TauCeti.UngradedAInfinityRightModuleHom.stasheff`, as a multilinear map in the algebra
inputs (`TauCeti.UngradedAInfinityRightModuleHom.relation_apply`). -/
noncomputable def relation
    (F : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M')) (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M') :=
  ∑ k : Fin (n + 1), (F (n - k)).compSplit (Mm.act k) (by have := k.isLt; omega) +
    ∑ k : Fin (n + 1), (Mm'.act (n - k)).compSplit (F k) (by have := k.isLt; omega) +
    ungradedStasheffDiffMultilinear F d n + ungradedStasheffMulMultilinear F n

variable (Mm Mm') in
/-- The relation of length `n` of a family `F` on its inputs: the left-hand side of the field
`TauCeti.UngradedAInfinityRightModuleHom.stasheff`. -/
theorem relation_apply
    (F : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M')) (n : ℕ)
    (a : Fin n → A) (m : M) :
    relation Mm Mm' F n a m =
      ∑ k : Fin (n + 1), F (n - k) (fun l => a ⟨k + l, by have := l.isLt; omega⟩)
          (Mm.act k (fun l => a ⟨l, by have := l.isLt; have := k.isLt; omega⟩) m) +
        ∑ k : Fin (n + 1), Mm'.act (n - k) (fun l => a ⟨k + l, by have := l.isLt; omega⟩)
          (F k (fun l => a ⟨l, by have := l.isLt; have := k.isLt; omega⟩) m) +
        ungradedStasheffDiff F d n a m + ungradedStasheffMul F n a m := by
  simp only [relation, _root_.add_apply, LinearMap.add_apply, _root_.sum_apply,
    LinearMap.sum_apply, MultilinearMap.compSplit_apply, ungradedStasheffDiffMultilinear_apply,
    ungradedStasheffMulMultilinear_apply]

variable (Mm Mm') in
/-- **The relation is additive in the components**: every term of the relations is additive in
the components, so the relation of `F + G` is the sum of those of `F` and `G`. -/
theorem relation_add
    (F G : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M')) (n : ℕ) :
    relation Mm Mm' (fun n => F n + G n) n = relation Mm Mm' F n + relation Mm Mm' G n :=
  MultilinearMap.ext fun a => LinearMap.ext fun m => by
    simp only [_root_.add_apply, LinearMap.add_apply, relation_apply, ungradedStasheffDiff_add,
      ungradedStasheffMul_add, map_add, sum_add_distrib]
    abel

/-- **The relation of a morphism vanishes**: this is its field
`TauCeti.UngradedAInfinityRightModuleHom.stasheff`. -/
theorem relation_eq_zero (f : UngradedAInfinityRightModuleHom Mm Mm') (n : ℕ) :
    relation Mm Mm' f.map n = 0 :=
  MultilinearMap.ext fun a => LinearMap.ext fun m => (relation_apply Mm Mm' _ n a m).trans <|
    f.stasheff n a m

/-- The **sum** of two morphisms, componentwise: `(f + g)_{n+1} = f_{n+1} + g_{n+1}`. Every term
of the relations is additive in the components, so the relations of `f + g` are the sums of
those of `f` and `g`. -/
@[no_expose] instance : Add (UngradedAInfinityRightModuleHom Mm Mm') where
  add f g :=
    { map := fun n => f.map n + g.map n
      stasheff := fun n a m => (relation_apply Mm Mm' _ n a m).symm.trans <|
        congr($(relation_add Mm Mm' f.map g.map n) a m).trans <| by
          rw [relation_eq_zero f, relation_eq_zero g, add_zero, _root_.zero_apply,
            LinearMap.zero_apply] }

@[simp]
theorem add_map (f g : UngradedAInfinityRightModuleHom Mm Mm') (n : ℕ) :
    (f + g).map n = f.map n + g.map n :=
  (rfl)

/-! ### Homotopies -/

/-- A **homotopy** between morphisms `f` and `g` of ungraded `A∞` right modules from `M` to `M'`: a
family of maps `h_{n+1} : M ⊗ A^{⊗ n} → M'`, here `map n`, whose morphism relation of every length
`n` sums to `f_{n+1} + g_{n+1}` instead of `0`:

`∑_{i + j = n} h_{j+1}(m_{i+1}(m, a₁, …, aᵢ), …) + ∑_{i + j = n} m'_{j+1}(h_{i+1}(m, a₁, …, aᵢ), …)`
`  + ∑_l h_{n+1}(m, …, d aₗ, …) + ∑_l h_n(m, …, aₗ aₗ₊₁, …) = f_{n+1}(m, a…) + g_{n+1}(m, a…)`.

Over a ring of characteristic two this is the relation `f - g = ∂h` of a homotopy of `A∞`
morphisms, every sign being `1`. Its length-zero case says that `h₁` is a chain homotopy between
`f₁` and `g₁`. -/
@[ext]
structure Homotopy (f g : UngradedAInfinityRightModuleHom Mm Mm') where
  /-- The component `h_{n+1}`, with `n` algebra inputs. -/
  map : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M')
  /-- The homotopy relation of length `n`. -/
  stasheff (n : ℕ) (a : Fin n → A) (m : M) :
    ∑ k : Fin (n + 1), map (n - k) (fun l => a ⟨k + l, by have := l.isLt; omega⟩)
        (Mm.act k (fun l => a ⟨l, by have := l.isLt; have := k.isLt; omega⟩) m) +
      ∑ k : Fin (n + 1), Mm'.act (n - k) (fun l => a ⟨k + l, by have := l.isLt; omega⟩)
        (map k (fun l => a ⟨l, by have := l.isLt; have := k.isLt; omega⟩) m) +
      ungradedStasheffDiff map d n a m + ungradedStasheffMul map n a m =
    f.map n a m + g.map n a m

namespace Homotopy

section Equivalence

variable {f g k : UngradedAInfinityRightModuleHom Mm Mm'}

/-- The zero homotopy from a morphism to itself, over a ring of characteristic two. -/
def refl [CharP R 2] (f : UngradedAInfinityRightModuleHom Mm Mm') : Homotopy f f where
  map := 0
  stasheff n a m := by
    cases n <;>
      simp [ungradedStasheffDiff_apply, ungradedStasheffMul_succ_apply,
        add_self_eq_zero_of_charTwo R]

@[simp]
theorem refl_map [CharP R 2] : (refl f).map = 0 :=
  (rfl)

/-- A homotopy between `f` and `g` is a homotopy between `g` and `f`, since its defect
`f_{n+1} + g_{n+1}` is symmetric. -/
def symm (H : Homotopy f g) : Homotopy g f where
  map := H.map
  stasheff n a m := by rw [H.stasheff, add_comm]

@[simp]
theorem symm_map (H : Homotopy f g) : H.symm.map = H.map :=
  (rfl)

/-- **The relation of a homotopy between `f` and `g` is `f + g`**: this is its field
`TauCeti.UngradedAInfinityRightModuleHom.Homotopy.stasheff`. -/
theorem relation_eq (H : Homotopy f g) (n : ℕ) : relation Mm Mm' H.map n = f.map n + g.map n :=
  MultilinearMap.ext fun a => LinearMap.ext fun m => (relation_apply Mm Mm' _ n a m).trans <|
    H.stasheff n a m

/-- The sum of homotopies between `f` and `g` and between `g` and `k` is a homotopy between `f`
and `k`, over a ring of characteristic two: its defect is `(f + g) + (g + k) = f + k`. -/
def trans [CharP R 2] (H : Homotopy f g) (H' : Homotopy g k) : Homotopy f k where
  map n := H.map n + H'.map n
  stasheff n a m := (relation_apply Mm Mm' _ n a m).symm.trans <|
    congr($(relation_add Mm Mm' H.map H'.map n) a m).trans <| by
      rw [H.relation_eq, H'.relation_eq]
      simp only [_root_.add_apply, LinearMap.add_apply]
      rw [add_assoc, ← add_assoc (g.map n a m), add_self_eq_zero_of_charTwo R, zero_add]

@[simp]
theorem trans_map [CharP R 2] (H : Homotopy f g) (H' : Homotopy g k) (n : ℕ) :
    (H.trans H').map n = H.map n + H'.map n :=
  (rfl)

/-- The zero homotopy between equal morphisms, over a ring of characteristic two. -/
def ofEq [CharP R 2] (h : f = g) : Homotopy f g where
  map := 0
  stasheff n a m := by
    subst h
    exact (refl f).stasheff n a m

@[simp]
theorem ofEq_map [CharP R 2] (h : f = g) : (ofEq h).map = 0 :=
  (rfl)

end Equivalence

variable [CharP R 2] {f g : UngradedAInfinityRightModuleHom Mm Mm'} (H : Homotopy f g)

/-- The components `(id_{n+1}, h_{n+1})` of the morphism
`TauCeti.UngradedAInfinityRightModuleHom.Homotopy.toConeHom`. -/
private noncomputable def coneHomMap (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M × M') where
  toFun a := ((id Mm).map n a).prod (H.map n a)
  map_update_add' a i x y := by
    ext <;> simp [MultilinearMap.map_update_add]
  map_update_smul' a i c x := by
    ext <;> simp [MultilinearMap.map_update_smul]

private theorem coneHomMap_apply (n : ℕ) (a : Fin n → A) (m : M) :
    H.coneHomMap n a m = ((id Mm).map n a m, H.map n a m) :=
  (rfl)

private theorem stasheffDiff_coneHomMap (n : ℕ) (a : Fin n → A) (m : M) :
    ungradedStasheffDiff H.coneHomMap d n a m =
      (ungradedStasheffDiff (id Mm).map d n a m, ungradedStasheffDiff H.map d n a m) := by
  refine Prod.ext ?_ ?_ <;>
    simp [ungradedStasheffDiff_apply, coneHomMap_apply, Prod.fst_sum, Prod.snd_sum]

private theorem stasheffMul_coneHomMap (n : ℕ) (a : Fin n → A) (m : M) :
    ungradedStasheffMul H.coneHomMap n a m =
      (ungradedStasheffMul (id Mm).map n a m, ungradedStasheffMul H.map n a m) := by
  cases n with
  | zero => simp [Prod.zero_eq_mk]
  | succ n =>
    refine Prod.ext ?_ ?_ <;>
      simp [ungradedStasheffMul_succ_apply, coneHomMap_apply, Prod.fst_sum, Prod.snd_sum]

/-- **A homotopy as a morphism into a mapping cone.** Over a ring of characteristic two, a
homotopy `h` between `f` and `g` gives the morphism `(id, h)` from `M` to the mapping cone of
`f + g`, with components `(id_{n+1}, h_{n+1})`. The first component of its relation is that of
the identity, and the second is the homotopy relation, where the cone contributes
`(f + g)_{n+1}(m, a…)`, which cancels `f_{n+1} + g_{n+1}`. -/
noncomputable def toConeHom : UngradedAInfinityRightModuleHom Mm (f + g).cone where
  map := H.coneHomMap
  stasheff n a m := by
    rw [stasheffDiff_coneHomMap, stasheffMul_coneHomMap]
    refine Prod.ext ?_ ?_
    · simpa [coneHomMap_apply, Prod.fst_sum] using (id Mm).stasheff n a m
    · simp only [coneHomMap_apply, cone_act_apply, Prod.snd_add, Prod.snd_sum, Prod.snd_zero,
        sum_add_distrib]
      rw [id_map_eq_strictMap, sum_strictMap]
      simp only [add_map, add_apply, LinearMap.add_apply, LinearMap.id_apply]
      have h := congrArg (· + (f.map n a m + g.map n a m)) (H.stasheff n a m)
      simp only [add_self_eq_zero_of_charTwo R] at h
      refine Eq.trans ?_ h
      abel

@[simp]
theorem toConeHom_map_apply (n : ℕ) (a : Fin n → A) (m : M) :
    H.toConeHom.map n a m = ((id Mm).map n a m, H.map n a m) :=
  (rfl)

end Homotopy

end UngradedAInfinityRightModuleHom

namespace UngradedAInfinityRightModuleHom

/-! ### Composition -/

section Comp

/-! The relations of a composite are checked on inputs written as blocks `bᵢ, …, bᵢ₊ⱼ₋₁` of one
sequence `b : ℕ → A` (`TauCeti.seqBlock`). Splitting the inputs then only moves the endpoints of
blocks, and the arities of the operations become natural numbers on which no tuple depends. -/

variable {N : Type*} [AddCommGroup N] [Module R N]

/-- The operation `φ j` of a family on the block of length `j` of `b` starting at `bᵢ`. -/
private def segOp (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] N))
    (b : ℕ → A) (i j : ℕ) : M →ₗ[R] N :=
  φ j (seqBlock b i j)

variable {P : Type*} [AddCommGroup P] [Module R P]

/-- The composite terms of a relation on a block. -/
private theorem sum_comp_seg
    (ψ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (N →ₗ[R] P))
    (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] N))
    (b : ℕ → A) (i s : ℕ) (m : M) :
    ∑ k : Fin (s + 1), ψ (s - k) (fun l => seqBlock b i s ⟨k + l, by have := l.isLt; omega⟩)
        (φ k (fun l => seqBlock b i s ⟨l, by have := l.isLt; have := k.isLt; omega⟩) m) =
      ∑ k ∈ range (s + 1), segOp ψ b (i + k) (s - k) (segOp φ b i k m) := by
  rw [← Fin.sum_univ_eq_sum_range
    (fun k => segOp ψ b (i + k) (s - k) (segOp φ b i k m))]
  refine sum_congr rfl fun k _ => ?_
  have h : (fun l : Fin (s - k) => seqBlock b i s ⟨k + l, by have := l.isLt; omega⟩) =
      seqBlock b (i + k) (s - k) := funext fun l => by simp [add_assoc]
  have h' : (fun l : Fin k => seqBlock b i s ⟨l, by have := l.isLt; have := k.isLt; omega⟩) =
      seqBlock b i k := funext fun l => by simp
  rw [h, h', segOp, segOp]

variable {M'' : Type*} [AddCommGroup M''] [Module R M''] {Mm : UngradedAInfinityRightModule d M}
  {Mm' : UngradedAInfinityRightModule d M'} {Mm'' : UngradedAInfinityRightModule d M''}

/-! The composite terms are computed for arbitrary families of multilinear maps, so that they serve
composites of morphisms and composites of homotopies with morphisms alike. -/

section CompMap

variable (ψ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M' →ₗ[R] M''))
  (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M'))

/-- The composite terms of a family `ψ` after a family `φ`: the component of length `n` is the sum
over `i + j = n` of `ψ_{j+1}(φ_{i+1}(m, a₁, …, aᵢ), aᵢ₊₁, …, aₙ)`. -/
noncomputable def compMap (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M'') :=
  ∑ k : Fin (n + 1), (ψ (n - k)).compSplit (φ k) (by omega : (k : ℕ) + (n - k) = n)

/-- The composite terms of `ψ` after `φ` on their inputs. -/
theorem compMap_apply (n : ℕ) (a : Fin n → A) (m : M) :
    compMap ψ φ n a m = ∑ k : Fin (n + 1), ψ (n - k)
      (fun l => a ⟨k + l, by have := l.isLt; omega⟩)
      (φ k (fun l => a ⟨l, by have := l.isLt; have := k.isLt; omega⟩) m) := by
  simp only [compMap, _root_.sum_apply, LinearMap.sum_apply, MultilinearMap.compSplit_apply]

/-- The composite terms with the zero family applied last vanish. -/
theorem compMap_zero_left (n : ℕ) :
    compMap (0 : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M' →ₗ[R] M''))
      φ n = 0 := by ext; simp [compMap_apply]

/-- The composite terms with the zero family applied first vanish. -/
theorem compMap_zero_right (n : ℕ) :
    compMap ψ (0 : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M'))
      n = 0 := by ext; simp [compMap_apply]

/-- The composite terms are additive in the family applied last. -/
theorem compMap_add_left
    (ψ' : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M' →ₗ[R] M'')) (n : ℕ) :
    compMap (fun k => ψ k + ψ' k) φ n = compMap ψ φ n + compMap ψ' φ n := by
  ext; simp [compMap_apply, sum_add_distrib]

/-- The composite terms are additive in the family applied first. -/
theorem compMap_add_right
    (φ' : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M')) (n : ℕ) :
    compMap ψ (fun k => φ k + φ' k) n = compMap ψ φ n + compMap ψ φ' n := by
  ext; simp [compMap_apply, sum_add_distrib]

private theorem segOp_compMap (b : ℕ → A) (i n : ℕ) (m : M) :
    segOp (compMap ψ φ) b i n m =
      ∑ k ∈ range (n + 1), segOp ψ b (i + k) (n - k) (segOp φ b i k m) := by
  rw [segOp, compMap_apply, sum_comp_seg]

/-- The composite terms of `ψ` after `φ` on a block split it into two consecutive blocks. -/
theorem compMap_seqBlock (b : ℕ → A) (i n : ℕ) (m : M) :
    compMap ψ φ n (seqBlock b i n) m =
      ∑ k ∈ range (n + 1), ψ (n - k) (seqBlock b (i + k) (n - k)) (φ k (seqBlock b i k) m) :=
  segOp_compMap ψ φ b i n m

/-- The relation of a family on a block, with the arities and positions of all its terms. -/
theorem relation_seqBlock (b : ℕ → A) (i s : ℕ) (m : M) :
    relation Mm Mm' φ s (seqBlock b i s) m =
      ∑ k ∈ range (s + 1), φ (s - k) (seqBlock b (i + k) (s - k)) (Mm.act k (seqBlock b i k) m) +
        ∑ k ∈ range (s + 1),
          Mm'.act (s - k) (seqBlock b (i + k) (s - k)) (φ k (seqBlock b i k) m) +
        ∑ l ∈ range s, φ s (seqBlock (Function.update b (i + l) (d (b (i + l)))) i s) m +
        ∑ l ∈ range (s - 1), φ (s - 1) (seqBlock (seqContract b (i + l)) i (s - 1)) m := by
  rw [relation_apply, sum_comp_seg, sum_comp_seg, ungradedStasheffDiff_seqBlock,
    ungradedStasheffMul_seqBlock, LinearMap.sum_apply, LinearMap.sum_apply]
  simp only [segOp]

/-- The terms of the relation of the composite terms in which an operation of `M` is followed by
the composite terms are those of the relations of `φ` followed by `ψ`. -/
private theorem sum_segOp_compMap_act (b : ℕ → A) (n : ℕ) (m : M) :
    ∑ k ∈ range (n + 1), segOp (compMap ψ φ) b k (n - k) (segOp Mm.act b 0 k m) =
      ∑ s ∈ range (n + 1), segOp ψ b s (n - s)
        (∑ k ∈ range (s + 1), segOp φ b k (s - k) (segOp Mm.act b 0 k m)) := by
  simp only [segOp_compMap, map_sum, Nat.sub_sub]
  rw [sum_range_succ_sum_range_succ_comm]
  simp only [Nat.add_sub_cancel_left]

/-- The terms of the relation of the composite terms in which they are followed by an operation
of `M''` are those of the relations of `ψ` following `φ`. -/
private theorem sum_act_segOp_compMap (b : ℕ → A) (n : ℕ) (m : M) :
    ∑ k ∈ range (n + 1), segOp Mm''.act b k (n - k) (segOp (compMap ψ φ) b 0 k m) =
      ∑ s ∈ range (n + 1), ∑ k ∈ range (n - s + 1), segOp Mm''.act b (s + k) (n - s - k)
        (segOp ψ b s k (segOp φ b 0 s m)) := by
  simp only [segOp_compMap, zero_add, map_sum]
  rw [sum_range_succ_sum_range_succ_comm]
  simp only [Nat.add_sub_cancel_left, Nat.sub_sub]

/-- The terms with an operation of `M'` between `φ` and `ψ`, which occur both in the relations of
`φ` followed by `ψ` and in those of `ψ` following `φ`. -/
private theorem sum_segOp_act_segOp (b : ℕ → A) (n : ℕ) (m : M) :
    ∑ s ∈ range (n + 1), segOp ψ b s (n - s)
        (∑ k ∈ range (s + 1), segOp Mm'.act b k (s - k) (segOp φ b 0 k m)) =
      ∑ s ∈ range (n + 1), ∑ k ∈ range (n - s + 1), segOp ψ b (s + k) (n - s - k)
        (segOp Mm'.act b s k (segOp φ b 0 s m)) := by
  simp only [map_sum]
  rw [sum_range_succ_sum_range_succ_comm]
  simp only [Nat.add_sub_cancel_left, Nat.sub_sub]

/-- The differential terms of the composite terms split into those of `φ` and those of `ψ`. -/
private theorem sum_segOp_compMap_update (b : ℕ → A) (n : ℕ) (m : M) :
    ∑ l ∈ range n, segOp (compMap ψ φ) (Function.update b l (d (b l))) 0 n m =
      ∑ s ∈ range (n + 1), segOp ψ b s (n - s)
          (∑ l ∈ range s, segOp φ (Function.update b l (d (b l))) 0 s m) +
        ∑ s ∈ range (n + 1), ∑ l ∈ range (n - s),
          segOp ψ (Function.update b (s + l) (d (b (s + l)))) s (n - s)
            (segOp φ b 0 s m) := by
  simp only [segOp_compMap, zero_add, map_sum]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  rw [← sum_range_add_sum_Ico _ (Nat.lt_succ_iff.mp (mem_range.mp hk)),
    sum_Ico_eq_sum_range]
  congr 1
  · refine sum_congr rfl fun l hl => ?_
    simp only [segOp, seqBlock_update_of_lt (n - k) _ (mem_range.mp hl)]
  · refine sum_congr rfl fun l _ => ?_
    simp only [segOp, seqBlock_update_of_le _ (by omega : 0 + k ≤ k + l)]

/-- The product terms of the composite terms split into those of `φ` and those of `ψ`. -/
private theorem sum_segOp_compMap_contract (b : ℕ → A) (n : ℕ) (m : M) :
    ∑ l ∈ range (n - 1), segOp (compMap ψ φ) (seqContract b l) 0 (n - 1) m =
      ∑ s ∈ range (n + 1), segOp ψ b s (n - s)
          (∑ l ∈ range (s - 1), segOp φ (seqContract b l) 0 (s - 1) m) +
        ∑ s ∈ range (n + 1), ∑ l ∈ range (n - s - 1),
          segOp ψ (seqContract b (s + l)) s (n - s - 1) (segOp φ b 0 s m) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ' _ (n + 1), sum_range_succ _ (n + 1)]
    simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.zero_sub, range_zero, sum_empty, map_zero,
      add_zero, Nat.add_sub_add_right, segOp_compMap, zero_add, map_sum,
      show ∀ k, n + 1 - k - 1 = n - k by omega]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [← sum_range_add_sum_Ico _ (Nat.lt_succ_iff.mp (mem_range.mp hk)),
      sum_Ico_eq_sum_range]
    congr 1
    · refine sum_congr rfl fun l hl => ?_
      simp only [segOp, seqBlock_seqContract_of_lt (n - k) (mem_range.mp hl)]
    · refine sum_congr rfl fun l _ => ?_
      simp only [segOp, seqBlock_seqContract_of_le (by omega : 0 + k ≤ k + l)]

/-- The relations of the composite terms: on blocks, the relation of length `n` of `ψ ∘ φ` is the
sum of the relations of `φ` of length `s` followed by `ψ`, and of the relations of `ψ` of length
`n - s` applied to the output of `φ`, for `s ≤ n`. The terms with an operation of `M'` between `φ`
and `ψ` occur in both and cancel in characteristic two. -/
private theorem relation_compMap_seqBlock [CharP R 2] (b : ℕ → A) (n : ℕ) (m : M) :
    relation Mm Mm'' (compMap ψ φ) n (seqBlock b 0 n) m =
      ∑ s ∈ range (n + 1), segOp ψ b s (n - s) (relation Mm Mm' φ s (seqBlock b 0 s) m) +
        ∑ s ∈ range (n + 1),
          relation Mm' Mm'' ψ (n - s) (seqBlock b s (n - s)) (segOp φ b 0 s m) := by
  simp only [relation_seqBlock, zero_add, map_add, sum_add_distrib]
  simp only [← segOp.eq_1]
  rw [sum_segOp_compMap_act, sum_act_segOp_compMap, sum_segOp_compMap_update,
    sum_segOp_compMap_contract, sum_segOp_act_segOp]
  -- The terms common to both families of relations cancel.
  generalize ∑ s ∈ range (n + 1), ∑ k ∈ range (n - s + 1), segOp ψ b (s + k) (n - s - k)
    (segOp Mm'.act b s k (segOp φ b 0 s m)) = c
  linear_combination (norm := abel) -add_self_eq_zero_of_charTwo R c

/-- **The Leibniz rule for the relation**: over a ring of characteristic two, the relation of the
composite terms `ψ ∘ φ` is `ψ` after the relation of `φ`, plus the relation of `ψ` after `φ`. So
the relation is a derivation for the composition of arbitrary families, morphisms or not. -/
theorem relation_compMap [CharP R 2] (n : ℕ) :
    relation Mm Mm'' (compMap ψ φ) n =
      compMap ψ (relation Mm Mm' φ) n + compMap (relation Mm' Mm'' ψ) φ n := by
  refine MultilinearMap.ext fun a => LinearMap.ext fun m => ?_
  obtain ⟨b, rfl⟩ := exists_eq_seqBlock a
  rw [relation_compMap_seqBlock (Mm' := Mm'), _root_.add_apply, LinearMap.add_apply,
    compMap_seqBlock, compMap_seqBlock]
  simp only [segOp, zero_add]

/-- The composition of families is associative. -/
theorem compMap_assoc {P : Type*} [AddCommGroup P] [Module R P]
    (χ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M'' →ₗ[R] P)) (n : ℕ) :
    compMap (compMap χ ψ) φ n = compMap χ (compMap ψ φ) n := by
  refine MultilinearMap.ext fun a => LinearMap.ext fun m => ?_
  obtain ⟨b, rfl⟩ := exists_eq_seqBlock a
  refine (segOp_compMap (compMap χ ψ) φ b 0 n m).trans
    (Eq.trans ?_ (segOp_compMap χ (compMap ψ φ) b 0 n m).symm)
  simp only [segOp_compMap, zero_add, map_sum, Nat.sub_sub]
  rw [sum_range_succ_sum_range_succ_comm]
  simp only [Nat.add_sub_cancel_left]

end CompMap

variable (g : UngradedAInfinityRightModuleHom Mm' Mm'') (f : UngradedAInfinityRightModuleHom Mm Mm')

/-- The relations of a composite vanish by the Leibniz rule, as those of `f` and `g` do. -/
private theorem compMap_stasheff [CharP R 2] (n : ℕ) (a : Fin n → A) (m : M) :
    relation Mm Mm'' (compMap g.map f.map) n a m = 0 := by
  have hf : relation Mm Mm' f.map = 0 := funext (relation_eq_zero f)
  have hg : relation Mm' Mm'' g.map = 0 := funext (relation_eq_zero g)
  rw [relation_compMap (Mm' := Mm'), hf, hg, compMap_zero_left, compMap_zero_right, add_zero,
    _root_.zero_apply, LinearMap.zero_apply]

/-- The **composite** `g ∘ f` of morphisms of ungraded `A∞` right modules, over a ring of
characteristic two. Its components are
`(g ∘ f)_{n+1}(m, a₁, …, aₙ) = ∑_{i + j = n} g_{j+1}(f_{i+1}(m, a₁, …, aᵢ), aᵢ₊₁, …, aₙ)`
(`TauCeti.UngradedAInfinityRightModuleHom.comp_map_apply`). -/
noncomputable def comp [CharP R 2] (g : UngradedAInfinityRightModuleHom Mm' Mm'')
    (f : UngradedAInfinityRightModuleHom Mm Mm') : UngradedAInfinityRightModuleHom Mm Mm'' where
  map := compMap g.map f.map
  stasheff n a m := (relation_apply Mm Mm'' _ n a m).symm.trans (compMap_stasheff g f n a m)

/-- The components of a composite: `(g ∘ f)_{n+1}(m, a₁, …, aₙ)` is the sum over `i + j = n` of
`g_{j+1}(f_{i+1}(m, a₁, …, aᵢ), aᵢ₊₁, …, aₙ)`. -/
theorem comp_map_apply [CharP R 2] (n : ℕ) (a : Fin n → A) (m : M) :
    (g.comp f).map n a m = ∑ k : Fin (n + 1), g.map (n - k)
      (fun l => a ⟨k + l, by have := l.isLt; omega⟩)
      (f.map k (fun l => a ⟨l, by have := l.isLt; have := k.isLt; omega⟩) m) :=
  compMap_apply g.map f.map n a m

/-- The first component of a composite is the composite of the first components. -/
@[simp]
theorem comp_map_zero [CharP R 2] (a : Fin 0 → A) (m : M) :
    (g.comp f).map 0 a m = g.map 0 a (f.map 0 a m) := by
  rw [comp_map_apply, Fin.sum_univ_one]
  congr 2
  funext l
  exact Fin.elim0 l

/-- If the components of `f` vanish from arity `K` on and those of `g` from arity `K'` on, the
components of the composite vanish from arity `K + K'` on. -/
theorem comp_map_eq_zero [CharP R 2] {K K' : ℕ} (hf : ∀ n, K ≤ n → f.map n = 0)
    (hg : ∀ n, K' ≤ n → g.map n = 0) {n : ℕ} (hn : K + K' ≤ n) : (g.comp f).map n = 0 := by
  refine MultilinearMap.ext fun a => LinearMap.ext fun m => ?_
  rw [comp_map_apply, _root_.zero_apply, LinearMap.zero_apply]
  refine sum_eq_zero fun k _ => ?_
  by_cases hk : K ≤ (k : ℕ)
  · rw [hf k hk, _root_.zero_apply, LinearMap.zero_apply, map_zero]
  · rw [hg (n - k) (by omega), _root_.zero_apply, LinearMap.zero_apply]

private theorem segOp_comp [CharP R 2] (b : ℕ → A) (i n : ℕ) (m : M) :
    segOp (g.comp f).map b i n m =
      ∑ k ∈ range (n + 1), segOp g.map b (i + k) (n - k) (segOp f.map b i k m) :=
  segOp_compMap g.map f.map b i n m

/-- The composite with the identity on the source is the morphism itself. -/
@[simp]
theorem comp_id [CharP R 2] : f.comp (id Mm) = f := by
  ext n a m
  obtain ⟨b, rfl⟩ := exists_eq_seqBlock a
  refine (segOp_comp f (id Mm) b 0 n m).trans ?_
  rw [sum_range_succ', sum_eq_zero fun k _ => by simp [segOp], zero_add]
  simp [segOp]

/-- The composite with the identity on the target is the morphism itself. -/
@[simp]
theorem id_comp [CharP R 2] : (id Mm'').comp g = g := by
  ext n a m
  obtain ⟨b, rfl⟩ := exists_eq_seqBlock a
  refine (segOp_comp (id Mm'') g b 0 n m).trans ?_
  rw [sum_range_succ, sum_eq_zero fun k hk => ?_, zero_add, Nat.sub_self]
  · simp [segOp]
  · obtain ⟨j, hj⟩ : ∃ j, n - k = j + 1 := ⟨n - k - 1, by have := mem_range.mp hk; omega⟩
    rw [hj]
    simp [segOp]

/-- The composite of strict morphisms is the strict morphism of the composite linear map. -/
@[simp]
theorem ofLinearMap_comp_ofLinearMap [CharP R 2] (L : M →ₗ[R] M') (L' : M' →ₗ[R] M'')
    (hL : ∀ n a m, L (Mm.act n a m) = Mm'.act n a (L m))
    (hL' : ∀ n a m, L' (Mm'.act n a m) = Mm''.act n a (L' m)) :
    (ofLinearMap Mm' Mm'' L' hL').comp (ofLinearMap Mm Mm' L hL) =
      ofLinearMap Mm Mm'' (L' ∘ₗ L) fun n a m => by simp only [LinearMap.comp_apply, hL, hL'] := by
  ext n a m
  obtain ⟨b, rfl⟩ := exists_eq_seqBlock a
  refine (segOp_comp _ _ b 0 n m).trans ?_
  rw [sum_range_succ', sum_eq_zero fun k _ => by simp [segOp], zero_add]
  cases n <;> simp [segOp]

/-- Composition of morphisms is associative. -/
@[simp]
theorem comp_assoc [CharP R 2] {Q : Type*} [AddCommGroup Q] [Module R Q]
    {Mq : UngradedAInfinityRightModule d Q} (h : UngradedAInfinityRightModuleHom Mm'' Mq) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  UngradedAInfinityRightModuleHom.ext <| funext <| compMap_assoc g.map f.map h.map

/-- Composition distributes over the sum of the morphisms composed after. -/
@[simp]
theorem add_comp [CharP R 2] (g₁ g₂ : UngradedAInfinityRightModuleHom Mm' Mm'') :
    (g₁ + g₂).comp f = g₁.comp f + g₂.comp f :=
  UngradedAInfinityRightModuleHom.ext <| funext <| compMap_add_left g₁.map f.map g₂.map

/-- Composition distributes over the sum of the morphisms composed first. -/
@[simp]
theorem comp_add [CharP R 2] (f₁ f₂ : UngradedAInfinityRightModuleHom Mm Mm') :
    g.comp (f₁ + f₂) = g.comp f₁ + g.comp f₂ :=
  UngradedAInfinityRightModuleHom.ext <| funext <| compMap_add_right g.map f₁.map f₂.map

end Comp

/-! ### Composites of homotopies with morphisms -/

section HomotopyComp

variable {L M'' : Type*} [AddCommGroup L] [Module R L] [AddCommGroup M''] [Module R M'']
  {Ml : UngradedAInfinityRightModule d L} {Mm : UngradedAInfinityRightModule d M}
  {Mm' : UngradedAInfinityRightModule d M'} {Mm'' : UngradedAInfinityRightModule d M''}

namespace Homotopy

variable {f g k : UngradedAInfinityRightModuleHom Mm Mm'}

/-- **Postcomposing a homotopy with a morphism**, over a ring of characteristic two. A homotopy `H`
between `f` and `g` gives a homotopy between `l ∘ f` and `l ∘ g`, with components
`∑_{i + j = n} l_{j+1}(h_{i+1}(m, a₁, …, aᵢ), aᵢ₊₁, …, aₙ)`
(`TauCeti.UngradedAInfinityRightModuleHom.Homotopy.compRight_map_apply`). -/
noncomputable def compRight [CharP R 2] (H : Homotopy f g)
    (l : UngradedAInfinityRightModuleHom Mm' Mm'') : Homotopy (l.comp f) (l.comp g) where
  map := compMap l.map H.map
  stasheff n a m := by
    obtain ⟨b, rfl⟩ := exists_eq_seqBlock a
    -- The field `stasheff` is `relation` of the components. On blocks, the relations of `H`
    -- followed by `l` give the components of `l ∘ f` and `l ∘ g`, and the relations of `l`
    -- following `H` vanish.
    refine (relation_apply Mm Mm'' _ n _ m).symm.trans <|
      (relation_compMap_seqBlock (Mm' := Mm') l.map H.map b n m).trans ?_
    rw [sum_eq_zero fun s _ => show relation Mm' Mm'' l.map (n - s) (seqBlock b s (n - s))
      (segOp H.map b 0 s m) = 0 by rw [relation_eq_zero l]; rfl, add_zero]
    simp only [H.relation_eq, _root_.add_apply, LinearMap.add_apply, map_add, sum_add_distrib,
      ← segOp.eq_1, segOp_comp, zero_add]

/-- The components of a postcomposed homotopy:
`∑_{i + j = n} l_{j+1}(h_{i+1}(m, a₁, …, aᵢ), aᵢ₊₁, …, aₙ)`. -/
theorem compRight_map_apply [CharP R 2] (H : Homotopy f g)
    (l : UngradedAInfinityRightModuleHom Mm' Mm'') (n : ℕ) (a : Fin n → A) (m : M) :
    (H.compRight l).map n a m = ∑ k : Fin (n + 1), l.map (n - k)
      (fun i => a ⟨k + i, by have := i.isLt; omega⟩)
      (H.map k (fun i => a ⟨i, by have := i.isLt; have := k.isLt; omega⟩) m) :=
  compMap_apply l.map H.map n a m

/-- The first component of a postcomposed homotopy is `l₁ ∘ h₁`. -/
@[simp]
theorem compRight_map_zero [CharP R 2] (H : Homotopy f g)
    (l : UngradedAInfinityRightModuleHom Mm' Mm'') (a : Fin 0 → A) (m : M) :
    (H.compRight l).map 0 a m = l.map 0 a (H.map 0 a m) := by
  rw [compRight_map_apply, Fin.sum_univ_one]
  congr 2
  funext i
  exact Fin.elim0 i

/-- **Precomposing a homotopy with a morphism**, over a ring of characteristic two. A homotopy `H`
between `f` and `g` gives a homotopy between `f ∘ l` and `g ∘ l`, with components
`∑_{i + j = n} h_{j+1}(l_{i+1}(m, a₁, …, aᵢ), aᵢ₊₁, …, aₙ)`
(`TauCeti.UngradedAInfinityRightModuleHom.Homotopy.compLeft_map_apply`). -/
noncomputable def compLeft [CharP R 2] (H : Homotopy f g)
    (l : UngradedAInfinityRightModuleHom Ml Mm) : Homotopy (f.comp l) (g.comp l) where
  map := compMap H.map l.map
  stasheff n a m := by
    obtain ⟨b, rfl⟩ := exists_eq_seqBlock a
    -- The field `stasheff` is `relation` of the components. On blocks, the relations of `l`
    -- followed by `H` vanish, and the relations of `H` following `l` give the components of
    -- `f ∘ l` and `g ∘ l`.
    refine (relation_apply Ml Mm' _ n _ m).symm.trans <|
      (relation_compMap_seqBlock (Mm' := Mm) H.map l.map b n m).trans ?_
    rw [sum_eq_zero fun s _ => by
      rw [relation_eq_zero l, _root_.zero_apply, LinearMap.zero_apply, map_zero], zero_add]
    simp only [H.relation_eq, _root_.add_apply, LinearMap.add_apply, sum_add_distrib,
      ← segOp.eq_1, segOp_comp, zero_add]

/-- The components of a precomposed homotopy:
`∑_{i + j = n} h_{j+1}(l_{i+1}(m, a₁, …, aᵢ), aᵢ₊₁, …, aₙ)`. -/
theorem compLeft_map_apply [CharP R 2] (H : Homotopy f g)
    (l : UngradedAInfinityRightModuleHom Ml Mm) (n : ℕ) (a : Fin n → A) (m : L) :
    (H.compLeft l).map n a m = ∑ k : Fin (n + 1), H.map (n - k)
      (fun i => a ⟨k + i, by have := i.isLt; omega⟩)
      (l.map k (fun i => a ⟨i, by have := i.isLt; have := k.isLt; omega⟩) m) :=
  compMap_apply H.map l.map n a m

/-- The first component of a precomposed homotopy is `h₁ ∘ l₁`. -/
@[simp]
theorem compLeft_map_zero [CharP R 2] (H : Homotopy f g)
    (l : UngradedAInfinityRightModuleHom Ml Mm) (a : Fin 0 → A) (m : L) :
    (H.compLeft l).map 0 a m = H.map 0 a (l.map 0 a m) := by
  rw [compLeft_map_apply, Fin.sum_univ_one]
  congr 2
  funext i
  exact Fin.elim0 i

/-- Postcomposing the zero homotopy gives the zero homotopy. -/
@[simp]
theorem refl_compRight [CharP R 2] (l : UngradedAInfinityRightModuleHom Mm' Mm'') :
    (refl f).compRight l = refl (l.comp f) := by
  ext n a m
  simp [compRight_map_apply]

/-- Precomposing the zero homotopy gives the zero homotopy. -/
@[simp]
theorem refl_compLeft [CharP R 2] (l : UngradedAInfinityRightModuleHom Ml Mm) :
    (refl f).compLeft l = refl (f.comp l) := by
  ext n a m
  simp [compLeft_map_apply]

/-- Postcomposition commutes with reversal of homotopies. -/
@[simp]
theorem symm_compRight [CharP R 2] (H : Homotopy f g)
    (l : UngradedAInfinityRightModuleHom Mm' Mm'') : H.symm.compRight l = (H.compRight l).symm :=
  (rfl)

/-- Precomposition commutes with reversal of homotopies. -/
@[simp]
theorem symm_compLeft [CharP R 2] (H : Homotopy f g) (l : UngradedAInfinityRightModuleHom Ml Mm) :
    H.symm.compLeft l = (H.compLeft l).symm :=
  (rfl)

/-- Postcomposition commutes with concatenation of homotopies. -/
@[simp]
theorem trans_compRight [CharP R 2] (H : Homotopy f g) (H' : Homotopy g k)
    (l : UngradedAInfinityRightModuleHom Mm' Mm'') :
    (H.trans H').compRight l = (H.compRight l).trans (H'.compRight l) := by
  ext n a m
  simp [compRight_map_apply, sum_add_distrib]

/-- Precomposition commutes with concatenation of homotopies. -/
@[simp]
theorem trans_compLeft [CharP R 2] (H : Homotopy f g) (H' : Homotopy g k)
    (l : UngradedAInfinityRightModuleHom Ml Mm) :
    (H.trans H').compLeft l = (H.compLeft l).trans (H'.compLeft l) := by
  ext n a m
  simp [compLeft_map_apply, sum_add_distrib]

end Homotopy

end HomotopyComp

/-! ### Strict units -/

section StrictUnit

variable {M'' : Type*} [AddCommGroup M''] [Module R M''] {Mm : UngradedAInfinityRightModule d M}
  {Mm' : UngradedAInfinityRightModule d M'} {Mm'' : UngradedAInfinityRightModule d M''}
  {S : Type*} {ι : S → A}

/-- A morphism of `A∞` modules is **strictly unital** for a family `ι` of elements of the algebra,
typically its idempotents, when every component `f_{n+1}`, `n ≥ 1`, vanishes as soon as one of its
algebra inputs is some `ι s`. The component `f₁` has no algebra input and is not constrained. -/
def IsStrictlyUnital (f : UngradedAInfinityRightModuleHom Mm Mm') (ι : S → A) : Prop :=
  ∀ n (a : Fin n → A) (i : Fin n) (s : S), a i = ι s → f.map n a = 0

/-- The defining property of a strictly unital morphism, for proving strict unitality without
unfolding the definition. -/
theorem isStrictlyUnital_iff {f : UngradedAInfinityRightModuleHom Mm Mm'} :
    f.IsStrictlyUnital ι ↔ ∀ n (a : Fin n → A) (i : Fin n) (s : S), a i = ι s → f.map n a = 0 :=
  Iff.rfl

/-- A component of a strictly unital morphism vanishes on a unit input. -/
theorem IsStrictlyUnital.map_eq_zero {f : UngradedAInfinityRightModuleHom Mm Mm'}
    (hf : f.IsStrictlyUnital ι) {n : ℕ} {a : Fin n → A} {i : Fin n} {s : S} (hi : a i = ι s) :
    f.map n a = 0 :=
  hf n a i s hi

/-- A morphism without higher components, `f_{n+1} = 0` for `n ≥ 1`, is strictly unital. -/
theorem isStrictlyUnital_of_map_add_one_eq_zero {f : UngradedAInfinityRightModuleHom Mm Mm'}
    (hf : ∀ n, f.map (n + 1) = 0) : f.IsStrictlyUnital ι := fun _ _ i _ _ => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero i.pos.ne'
  rw [hf n, _root_.zero_apply]

/-- A strict morphism is strictly unital. -/
theorem isStrictlyUnital_ofLinearMap [CharP R 2] (L : M →ₗ[R] M')
    (hL : ∀ n a m, L (Mm.act n a m) = Mm'.act n a (L m)) :
    (ofLinearMap Mm Mm' L hL).IsStrictlyUnital ι :=
  isStrictlyUnital_of_map_add_one_eq_zero (ofLinearMap_map_add_one L hL)

/-- The identity morphism is strictly unital. -/
theorem isStrictlyUnital_id [CharP R 2] : (id Mm).IsStrictlyUnital ι :=
  isStrictlyUnital_of_map_add_one_eq_zero id_map_add_one

/-- A sum of strictly unital morphisms is strictly unital. -/
theorem IsStrictlyUnital.add {f g : UngradedAInfinityRightModuleHom Mm Mm'}
    (hf : f.IsStrictlyUnital ι) (hg : g.IsStrictlyUnital ι) : (f + g).IsStrictlyUnital ι :=
  fun _ _ _ _ hi => by
    rw [add_map, _root_.add_apply, hf.map_eq_zero hi, hg.map_eq_zero hi, add_zero]

/-- The composite terms of two families vanishing on unit inputs vanish on unit inputs. -/
private theorem compMap_eq_zero_of_eq
    {ψ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M' →ₗ[R] M'')}
    {φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M')}
    (hψ : ∀ n (a : Fin n → A) (i : Fin n) (s : S), a i = ι s → ψ n a = 0)
    (hφ : ∀ n (a : Fin n → A) (i : Fin n) (s : S), a i = ι s → φ n a = 0) {n : ℕ}
    {a : Fin n → A} {i : Fin n} {s : S} (hi : a i = ι s) : compMap ψ φ n a = 0 := by
  refine LinearMap.ext fun m => ?_
  rw [compMap_apply, LinearMap.zero_apply]
  -- In each term `ψ_{j+1}(φ_{i+1}(m, a₁, …, aᵢ), aᵢ₊₁, …, aₙ)`, the unit input lies among the
  -- inputs of `φ_{i+1}` or among those of `ψ_{j+1}`.
  refine sum_eq_zero fun k _ => ?_
  by_cases hik : (i : ℕ) < k
  · rw [hφ _ _ ⟨i, hik⟩ s (by simpa using hi), LinearMap.zero_apply, map_zero]
  · rw [hψ _ _ ⟨i - k, by omega⟩ s (by rw [← hi]; congr 1; ext; simp; omega),
      LinearMap.zero_apply]

/-- **A composite of strictly unital morphisms is strictly unital.** -/
theorem IsStrictlyUnital.comp [CharP R 2] {g : UngradedAInfinityRightModuleHom Mm' Mm''}
    {f : UngradedAInfinityRightModuleHom Mm Mm'} (hg : g.IsStrictlyUnital ι)
    (hf : f.IsStrictlyUnital ι) : (g.comp f).IsStrictlyUnital ι :=
  fun _ _ _ _ hi => compMap_eq_zero_of_eq hg hf hi

/-- **The mapping cone of a strictly unital morphism of strictly unital modules is strictly
unital.** -/
theorem IsStrictlyUnital.cone {f : UngradedAInfinityRightModuleHom Mm Mm'}
    (hf : f.IsStrictlyUnital ι) (hMm : Mm.IsStrictlyUnital ι) (hMm' : Mm'.IsStrictlyUnital ι) :
    f.cone.IsStrictlyUnital ι :=
  -- The operations of arity at least three of the cone are built from those of the two modules
  -- and the components of the morphism.
  (UngradedAInfinityRightModule.isStrictlyUnital_iff _).2 fun _ hn _ _ _ hi =>
    LinearMap.ext fun p => by
      simp [hMm.act_eq_zero hn hi, hMm'.act_eq_zero hn hi, hf.map_eq_zero hi]

/-- A homotopy between morphisms of `A∞` modules is **strictly unital** for a family `ι` of
elements of the algebra when every component `h_{n+1}`, `n ≥ 1`, vanishes as soon as one of its
algebra inputs is some `ι s`. -/
def Homotopy.IsStrictlyUnital {f g : UngradedAInfinityRightModuleHom Mm Mm'} (H : Homotopy f g)
    (ι : S → A) : Prop :=
  ∀ n (a : Fin n → A) (i : Fin n) (s : S), a i = ι s → H.map n a = 0

/-- The defining property of a strictly unital homotopy, for proving strict unitality without
unfolding the definition. -/
theorem Homotopy.isStrictlyUnital_iff {f g : UngradedAInfinityRightModuleHom Mm Mm'}
    {H : Homotopy f g} :
    H.IsStrictlyUnital ι ↔ ∀ n (a : Fin n → A) (i : Fin n) (s : S), a i = ι s → H.map n a = 0 :=
  Iff.rfl

/-- A component of a strictly unital homotopy vanishes on a unit input. -/
theorem Homotopy.IsStrictlyUnital.map_eq_zero {f g : UngradedAInfinityRightModuleHom Mm Mm'}
    {H : Homotopy f g} (hH : H.IsStrictlyUnital ι) {n : ℕ} {a : Fin n → A} {i : Fin n} {s : S}
    (hi : a i = ι s) : H.map n a = 0 :=
  hH n a i s hi

/-- **A strictly unital homotopy gives a strictly unital morphism into the mapping cone**: the
components `(id_{n+1}, h_{n+1})` of `TauCeti.UngradedAInfinityRightModuleHom.Homotopy.toConeHom`
with algebra inputs are `(0, h_{n+1})`. -/
theorem Homotopy.IsStrictlyUnital.toConeHom [CharP R 2]
    {f g : UngradedAInfinityRightModuleHom Mm Mm'} {H : Homotopy f g}
    (hH : H.IsStrictlyUnital ι) : H.toConeHom.IsStrictlyUnital ι :=
  fun _ _ i _ hi => LinearMap.ext fun m => by
    simp [hH.map_eq_zero hi, id_map_eq_zero i.pos.ne']

/-- **Postcomposing a strictly unital homotopy with a strictly unital morphism gives a strictly
unital homotopy.** -/
theorem Homotopy.IsStrictlyUnital.compRight [CharP R 2]
    {f g : UngradedAInfinityRightModuleHom Mm Mm'} {H : Homotopy f g}
    {l : UngradedAInfinityRightModuleHom Mm' Mm''} (hH : H.IsStrictlyUnital ι)
    (hl : l.IsStrictlyUnital ι) : (H.compRight l).IsStrictlyUnital ι :=
  fun _ _ _ _ hi => compMap_eq_zero_of_eq hl hH hi

/-- **Precomposing a strictly unital homotopy with a strictly unital morphism gives a strictly
unital homotopy.** -/
theorem Homotopy.IsStrictlyUnital.compLeft [CharP R 2] {L : Type*} [AddCommGroup L] [Module R L]
    {Ml : UngradedAInfinityRightModule d L} {f g : UngradedAInfinityRightModuleHom Mm Mm'}
    {H : Homotopy f g} {l : UngradedAInfinityRightModuleHom Ml Mm} (hH : H.IsStrictlyUnital ι)
    (hl : l.IsStrictlyUnital ι) : (H.compLeft l).IsStrictlyUnital ι :=
  fun _ _ _ _ hi => compMap_eq_zero_of_eq hH hl hi

end StrictUnit

/-! ### Restriction to submodules -/

section Restrict

variable {M'' : Type*} [AddCommGroup M''] [Module R M''] {Mm : UngradedAInfinityRightModule d M}
  {Mm' : UngradedAInfinityRightModule d M'} {Mm'' : UngradedAInfinityRightModule d M''}
  {P : Submodule R M} {P' : Submodule R M'} {P'' : Submodule R M''}
  {Pm : UngradedAInfinityRightModule d P} {Pm' : UngradedAInfinityRightModule d P'}
  {Pm'' : UngradedAInfinityRightModule d P''}
  (hPm : ∀ n (a : Fin n → A) (m : P), (Pm.act n a m : M) = Mm.act n a m)
  (hPm' : ∀ n (a : Fin n → A) (m : P'), (Pm'.act n a m : M') = Mm'.act n a m)
  (hPm'' : ∀ n (a : Fin n → A) (m : P''), (Pm''.act n a m : M'') = Mm''.act n a m)

include hPm hPm' in
/-- The relation of length `n` of a restricted family, read in `M'`, is the relation of the
family at an element of `P`. -/
private theorem coe_restrictLinearMap_stasheff
    (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M'))
    (hφ : ∀ n (a : Fin n → A), ∀ m ∈ P, φ n a m ∈ P') (n : ℕ) (a : Fin n → A) (m : P) :
    ((∑ k : Fin (n + 1), (φ (n - k)).restrictLinearMap (hφ _)
        (fun l => a ⟨k + l, by have := l.isLt; omega⟩)
        (Pm.act k (fun l => a ⟨l, by have := l.isLt; have := k.isLt; omega⟩) m) +
      ∑ k : Fin (n + 1), Pm'.act (n - k) (fun l => a ⟨k + l, by have := l.isLt; omega⟩)
        ((φ k).restrictLinearMap (hφ k)
          (fun l => a ⟨l, by have := l.isLt; have := k.isLt; omega⟩) m) +
      ungradedStasheffDiff (fun k => (φ k).restrictLinearMap (hφ k)) d n a m +
      ungradedStasheffMul (fun k => (φ k).restrictLinearMap (hφ k)) n a m : P') : M') =
    ∑ k : Fin (n + 1), φ (n - k) (fun l => a ⟨k + l, by have := l.isLt; omega⟩)
        (Mm.act k (fun l => a ⟨l, by have := l.isLt; have := k.isLt; omega⟩) m) +
      ∑ k : Fin (n + 1), Mm'.act (n - k) (fun l => a ⟨k + l, by have := l.isLt; omega⟩)
        (φ k (fun l => a ⟨l, by have := l.isLt; have := k.isLt; omega⟩) m) +
      ungradedStasheffDiff φ d n a m + ungradedStasheffMul φ n a m := by
  cases n with
  | zero => simp [ungradedStasheffDiff_apply, hPm, hPm']
  | succ n => simp [ungradedStasheffDiff_apply, ungradedStasheffMul_succ_apply, hPm, hPm']

/-- **The restriction of a morphism to submodules.** Let `P ⊆ M` and `P' ⊆ M'` carry `A∞` module
structures whose operations are those of `M` and `M'`, such as the restrictions
`TauCeti.UngradedAInfinityRightModule.restrict` to submodules preserved by the operations. If
every component of `f` sends `P` into `P'`, the components of `f` restricted to `P` form a
morphism between these modules. -/
noncomputable def restrict (f : UngradedAInfinityRightModuleHom Mm Mm')
    (hf : ∀ n (a : Fin n → A), ∀ m ∈ P, f.map n a m ∈ P') :
    UngradedAInfinityRightModuleHom Pm Pm' where
  map n := (f.map n).restrictLinearMap (hf n)
  stasheff n a m := Subtype.ext <| by
    rw [coe_restrictLinearMap_stasheff hPm hPm', f.stasheff, ZeroMemClass.coe_zero]

/-- The components of the restriction of `f` are those of `f`. -/
@[simp]
theorem coe_restrict_map_apply (f : UngradedAInfinityRightModuleHom Mm Mm')
    (hf : ∀ n (a : Fin n → A), ∀ m ∈ P, f.map n a m ∈ P') (n : ℕ) (a : Fin n → A) (m : P) :
    ((f.restrict hPm hPm' hf).map n a m : M') = f.map n a m :=
  (f.map n).coe_restrictLinearMap_apply (hf n) a m

/-- The restriction of the identity morphism is the identity morphism. -/
@[simp]
theorem restrict_id [CharP R 2] (hf : ∀ n (a : Fin n → A), ∀ m ∈ P, (id Mm).map n a m ∈ P) :
    (id Mm).restrict hPm hPm hf = id Pm := by
  ext n a m
  cases n <;> simp

/-- The restriction of a composite is the composite of the restrictions. -/
theorem restrict_comp [CharP R 2] (g : UngradedAInfinityRightModuleHom Mm' Mm'')
    (f : UngradedAInfinityRightModuleHom Mm Mm')
    (hg : ∀ n (a : Fin n → A), ∀ m ∈ P', g.map n a m ∈ P'')
    (hf : ∀ n (a : Fin n → A), ∀ m ∈ P, f.map n a m ∈ P')
    (hgf : ∀ n (a : Fin n → A), ∀ m ∈ P, (g.comp f).map n a m ∈ P'') :
    (g.comp f).restrict hPm hPm'' hgf =
      (g.restrict hPm' hPm'' hg).comp (f.restrict hPm hPm' hf) := by
  ext n a m
  simp [comp_map_apply]

/-- The restriction of a strictly unital morphism is strictly unital. -/
theorem IsStrictlyUnital.restrict {S : Type*} {ι : S → A}
    {f : UngradedAInfinityRightModuleHom Mm Mm'} (hf : f.IsStrictlyUnital ι)
    (hfP : ∀ n (a : Fin n → A), ∀ m ∈ P, f.map n a m ∈ P') :
    (f.restrict hPm hPm' hfP).IsStrictlyUnital ι := fun _ _ _ _ hi =>
  LinearMap.ext fun _ => Subtype.ext (by simp [hf.map_eq_zero hi])

/-- **The restriction of a homotopy to submodules.** If every component of the homotopy `H`
between `f` and `g` sends `P` into `P'`, its components restricted to `P` form a homotopy between
the restrictions of `f` and `g`. -/
noncomputable def Homotopy.restrict {f g : UngradedAInfinityRightModuleHom Mm Mm'}
    (H : Homotopy f g) (hf : ∀ n (a : Fin n → A), ∀ m ∈ P, f.map n a m ∈ P')
    (hg : ∀ n (a : Fin n → A), ∀ m ∈ P, g.map n a m ∈ P')
    (hH : ∀ n (a : Fin n → A), ∀ m ∈ P, H.map n a m ∈ P') :
    Homotopy (f.restrict hPm hPm' hf) (g.restrict hPm hPm' hg) where
  map n := (H.map n).restrictLinearMap (hH n)
  stasheff n a m := Subtype.ext <| by
    rw [coe_restrictLinearMap_stasheff hPm hPm', H.stasheff, Submodule.coe_add,
      coe_restrict_map_apply, coe_restrict_map_apply]

/-- The components of the restriction of `H` are those of `H`. -/
@[simp]
theorem Homotopy.coe_restrict_map_apply {f g : UngradedAInfinityRightModuleHom Mm Mm'}
    (H : Homotopy f g) (hf : ∀ n (a : Fin n → A), ∀ m ∈ P, f.map n a m ∈ P')
    (hg : ∀ n (a : Fin n → A), ∀ m ∈ P, g.map n a m ∈ P')
    (hH : ∀ n (a : Fin n → A), ∀ m ∈ P, H.map n a m ∈ P') (n : ℕ) (a : Fin n → A) (m : P) :
    ((H.restrict hPm hPm' hf hg hH).map n a m : M') = H.map n a m :=
  (H.map n).coe_restrictLinearMap_apply (hH n) a m

/-- The components of a composite of morphisms sending `P` into `P'` and `P'` into `P''` send `P`
into `P''`. -/
theorem comp_map_mem [CharP R 2] {g : UngradedAInfinityRightModuleHom Mm' Mm''}
    {f : UngradedAInfinityRightModuleHom Mm Mm'}
    (hg : ∀ n (a : Fin n → A), ∀ m ∈ P', g.map n a m ∈ P'')
    (hf : ∀ n (a : Fin n → A), ∀ m ∈ P, f.map n a m ∈ P') (n : ℕ) (a : Fin n → A) {m : M}
    (hm : m ∈ P) : (g.comp f).map n a m ∈ P'' := by
  rw [comp_map_apply]
  exact sum_mem fun k _ => hg _ _ _ (hf _ _ _ hm)

/-- **The restriction of a homotopy out of a composite.** If the components of `f`, `g`, `k` and of
the homotopy `H` between `g ∘ f` and `k` preserve the submodules, the restriction of `H` is a
homotopy between the composite of the restrictions of `f` and `g` and the restriction of `k`
(`TauCeti.UngradedAInfinityRightModuleHom.restrict_comp`). -/
noncomputable def Homotopy.restrictComp [CharP R 2] {g : UngradedAInfinityRightModuleHom Mm' Mm''}
    {f : UngradedAInfinityRightModuleHom Mm Mm'} {k : UngradedAInfinityRightModuleHom Mm Mm''}
    (H : Homotopy (g.comp f) k) (hg : ∀ n (a : Fin n → A), ∀ m ∈ P', g.map n a m ∈ P'')
    (hf : ∀ n (a : Fin n → A), ∀ m ∈ P, f.map n a m ∈ P')
    (hk : ∀ n (a : Fin n → A), ∀ m ∈ P, k.map n a m ∈ P'')
    (hH : ∀ n (a : Fin n → A), ∀ m ∈ P, H.map n a m ∈ P'') :
    Homotopy ((g.restrict hPm' hPm'' hg).comp (f.restrict hPm hPm' hf)) (k.restrict hPm hPm'' hk) :=
  (ofEq (restrict_comp hPm hPm' hPm'' g f hg hf fun n a _ => comp_map_mem hg hf n a).symm).trans
    (H.restrict hPm hPm'' _ hk hH)

/-- The components of the restriction of a homotopy out of a composite are those of the
homotopy. -/
@[simp]
theorem Homotopy.coe_restrictComp_map_apply [CharP R 2]
    {g : UngradedAInfinityRightModuleHom Mm' Mm''} {f : UngradedAInfinityRightModuleHom Mm Mm'}
    {k : UngradedAInfinityRightModuleHom Mm Mm''} (H : Homotopy (g.comp f) k)
    (hg : ∀ n (a : Fin n → A), ∀ m ∈ P', g.map n a m ∈ P'')
    (hf : ∀ n (a : Fin n → A), ∀ m ∈ P, f.map n a m ∈ P')
    (hk : ∀ n (a : Fin n → A), ∀ m ∈ P, k.map n a m ∈ P'')
    (hH : ∀ n (a : Fin n → A), ∀ m ∈ P, H.map n a m ∈ P'') (n : ℕ) (a : Fin n → A) (m : P) :
    ((H.restrictComp hPm hPm' hPm'' hg hf hk hH).map n a m : M'') = H.map n a m := by
  simp [restrictComp]

/-- The restriction of a strictly unital homotopy is strictly unital. -/
theorem Homotopy.IsStrictlyUnital.restrict {S : Type*} {ι : S → A}
    {f g : UngradedAInfinityRightModuleHom Mm Mm'} {H : Homotopy f g} (hH : H.IsStrictlyUnital ι)
    (hf : ∀ n (a : Fin n → A), ∀ m ∈ P, f.map n a m ∈ P')
    (hg : ∀ n (a : Fin n → A), ∀ m ∈ P, g.map n a m ∈ P')
    (hHP : ∀ n (a : Fin n → A), ∀ m ∈ P, H.map n a m ∈ P') :
    (H.restrict hPm hPm' hf hg hHP).IsStrictlyUnital ι := fun _ _ _ _ hi =>
  LinearMap.ext fun _ => Subtype.ext (by simp [hH.map_eq_zero hi])

end Restrict

end UngradedAInfinityRightModuleHom

/-! ### Differential modules -/

namespace IsUngradedDGRightModule

variable [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] [Module Aᵐᵒᵖ M'] [IsScalarTower R Aᵐᵒᵖ M']
  {dM : M →ₗ[R] M} {dM' : M' →ₗ[R] M'}

/-- **Chain maps of differential modules are `A∞` morphisms.** Over a ring of characteristic two,
an `A`-linear map `g` of differential right modules commuting with the differentials is a strict
morphism of the associated `A∞` modules, with `f₁ = g` and `f_{n+1} = 0` for `n ≥ 1`. -/
noncomputable def toUngradedAInfinityRightModuleHom [CharP R 2]
    (hM : IsUngradedDGRightModule d dM) (hM' : IsUngradedDGRightModule d dM')
    (g : M →ₗ[Aᵐᵒᵖ] M') (hg : ∀ m, g (dM m) = dM' (g m)) :
    UngradedAInfinityRightModuleHom hM.toUngradedAInfinityRightModule
      hM'.toUngradedAInfinityRightModule :=
  .ofLinearMap _ _ (g.restrictScalars R) fun n a m => by
    rcases n with _ | _ | n
    · simp [hg]
    · simp
    · simp

@[simp]
theorem toUngradedAInfinityRightModuleHom_map_zero [CharP R 2]
    (hM : IsUngradedDGRightModule d dM) (hM' : IsUngradedDGRightModule d dM')
    (g : M →ₗ[Aᵐᵒᵖ] M') (hg : ∀ m, g (dM m) = dM' (g m)) (a : Fin 0 → A) (m : M) :
    (toUngradedAInfinityRightModuleHom hM hM' g hg).map 0 a m = g m :=
  (rfl)

@[simp]
theorem toUngradedAInfinityRightModuleHom_map_add_one [CharP R 2]
    (hM : IsUngradedDGRightModule d dM) (hM' : IsUngradedDGRightModule d dM')
    (g : M →ₗ[Aᵐᵒᵖ] M') (hg : ∀ m, g (dM m) = dM' (g m)) (n : ℕ) :
    (toUngradedAInfinityRightModuleHom hM hM' g hg).map (n + 1) = 0 :=
  (rfl)

/-- A chain map of differential modules, viewed as a morphism of `A∞` modules, is strictly unital
for every family of elements of the algebra. -/
theorem isStrictlyUnital_toUngradedAInfinityRightModuleHom [CharP R 2] {S : Type*} {ι : S → A}
    (hM : IsUngradedDGRightModule d dM) (hM' : IsUngradedDGRightModule d dM')
    (g : M →ₗ[Aᵐᵒᵖ] M') (hg : ∀ m, g (dM m) = dM' (g m)) :
    (toUngradedAInfinityRightModuleHom hM hM' g hg).IsStrictlyUnital ι :=
  UngradedAInfinityRightModuleHom.isStrictlyUnital_of_map_add_one_eq_zero
    (toUngradedAInfinityRightModuleHom_map_add_one hM hM' g hg)

end IsUngradedDGRightModule

end TauCeti
