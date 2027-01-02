/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule.Homogeneous.Eigenspace
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule.Homogeneous.Open
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.Orbit
import TauCeti.RingTheory.Derivation.TrivSqZeroExt

/-!
# Infinitesimally rigid closed orbits

Let `G = Spec H` be a geometrically reduced affine group of finite type over a field `k`, acting on
an affine scheme `X = Spec A` of finite type, and let `q` be a rational point of `X` whose orbit is
closed. Suppose that `q` is infinitesimally rigid: every `k[ε]`-valued point of `X` over `q` is the
translate of `q` by a `k[ε]`-valued point of `G`. This file shows that the orbit of `q` is then open
and closed, and that it is cut out by an invariant idempotent function on `X`.

It follows that on the invariants `N^G` of every equivariant module `N`, the generalized eigenspace
of the invariant functions `A^G` at `q` is the joint eigenspace. Lafforgue and Zhu use this for the
cohomology of the stacks of shtukas. There `X` is a space of Langlands parameters and `q` is an
elliptic parameter `σ`, whose orbit is closed. The rigidity of `σ` is the vanishing of the first
cohomology with coefficients in the adjoint representation of `σ`. The conclusion is that the
generalized eigenspaces of the excursion operators at `σ` are eigenspaces.

## Main results

* `TauCeti.ComoduleAlgebra.exists_mem_coinvariants_ker_orbitAlgHom_eq_span_of_isClosed_orbit`: a
  closed orbit of an infinitesimally rigid point is cut out by an invariant idempotent.
* `TauCeti.IsRelativeHopfModule.maxGenCharSpace_eq_iInf_eigenspace_of_isClosed_orbit`: at such a
  point, the generalized eigenspace of the invariant functions is the joint eigenspace.

## References

* [V. Lafforgue, X. Zhu, *Décomposition au-dessus des paramètres de Langlands
  elliptiques*](https://arxiv.org/abs/1811.07976), §§1, 4 and 7.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
open scoped DualNumber

universe u

/-- The affine group scheme `G = Spec H` over `Spec R`. -/
local notation "𝐆[" R ", " H "]" =>
  Grp.X (Functor.obj (hopfSpec (CommRingCat.of R)) (op (CommHopfAlgCat.of R H)))

/-- The affine scheme `X = Spec A` over `Spec R`. -/
local notation "𝐗[" R ", " A "]" =>
  Functor.obj (algSpec (CommRingCat.of R)) (op (CommAlgCat.of R A))

namespace TauCeti

attribute [local instance] ComoduleAlgebra.specModObj

open ComoduleAlgebra (orbitAlgHom)

variable {k H A : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
  [ComoduleAlgebra k H A] [Algebra.FiniteType k H] [Algebra.FiniteType k A]
  [Algebra.IsGeometricallyReduced k H]
  {x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ 𝐗[k, A]} {q : A →ₐ[k] k}
  (hq : toUnit 𝐗[k, k] ≫ x = (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom q).op)
  (hx : IsClosed (SchemeAction.orbit 𝐆[k, H] x))
  (hrig : ∀ p : A →ₐ[k] k[ε], (TrivSqZeroExt.fstHom k k k).comp p = q →
    ∃ g : H →ₐ[k] k[ε], g.comp (orbitAlgHom H q) = p)

include hq hx hrig

/-- **A closed orbit of an infinitesimally rigid point is open.** Let `G = Spec H` be a
geometrically reduced affine group of finite type over a field `k`, acting on `X = Spec A` of finite
type. Let the rational point `x` of `X`, given by `q : A → k`, have a closed orbit, and suppose that
every `k[ε]`-valued point of `X` over `q` is the translate of `q` by a `k[ε]`-valued point of `G`.
Then the orbit of `x` is the open and closed subscheme `e = 1` for an invariant idempotent `e` of
`A`. -/
theorem ComoduleAlgebra.exists_mem_coinvariants_ker_orbitAlgHom_eq_span_of_isClosed_orbit :
    ∃ e ∈ coinvariants k H A, IsIdempotentElem e ∧
      RingHom.ker (orbitAlgHom H q : A →+* H) = Ideal.span {1 - e} := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have := faithfullyFlat_range_orbitAlgHom hq hx
  have := smooth_range_orbitAlgHom (H := H) q
  exact (exists_mem_coinvariants_ker_orbitAlgHom_eq_span_iff (IsNoetherian.noetherian _)).mpr
    ((orbitAlgHom H q).ker_le_ker_sq_of_forall_exists_comp_eq hrig)

/-- **At an infinitesimally rigid point with a closed orbit, generalized eigenspaces are
eigenspaces.** Under the hypotheses of
`TauCeti.ComoduleAlgebra.exists_mem_coinvariants_ker_orbitAlgHom_eq_span_of_isClosed_orbit`, let `N`
be a relative Hopf module over `A`. On the invariants of `N`, the generalized eigenspace of the
invariant functions `A^G` for the character `a ↦ q a` is the joint eigenspace. -/
theorem IsRelativeHopfModule.maxGenCharSpace_eq_iInf_eigenspace_of_isClosed_orbit {N : Type*}
    [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N] [Comodule k H N]
    [IsRelativeHopfModule k H A N] :
    (fixedAction k H A N).maxGenCharSpace (fun a ↦ q a) =
      ⨅ a, (fixedAction k H A N a).eigenspace (q a) := by
  obtain ⟨e, he, hidem, hI⟩ :=
    ComoduleAlgebra.exists_mem_coinvariants_ker_orbitAlgHom_eq_span_of_isClosed_orbit hq hx hrig
  exact maxGenCharSpace_eq_iInf_eigenspace he hidem hI

end TauCeti
