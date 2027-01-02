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
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Quotient
import TauCeti.AlgebraicGeometry.AffineGroupScheme.FiniteType
import TauCeti.AlgebraicGeometry.GroupAction.ClosedOrbit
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

Infinitesimal rigidity also gives a criterion for an orbit to be closed, over an algebraically
closed field. Let `Z` be the closure of the orbit of `q`. Suppose that every rational point of `Z`
with closed orbit is infinitesimally rigid in `Z`. Then the orbit of `q` is closed. Indeed `Z`
contains a closed orbit, which is open and closed in `Z`, and the dense orbit of `q` meets it.

## Main results

* `TauCeti.ComoduleAlgebra.exists_mem_coinvariants_ker_orbitAlgHom_eq_span_of_isClosed_orbit`: a
  closed orbit of an infinitesimally rigid point is cut out by an invariant idempotent.
* `TauCeti.IsRelativeHopfModule.maxGenCharSpace_eq_iInf_eigenspace_of_isClosed_orbit`: at such a
  point, the generalized eigenspace of the invariant functions is the joint eigenspace.
* `TauCeti.ComoduleAlgebra.hasClosedOrbit_of_forall_exists_comp_orbitAlgHom_eq`: an orbit is closed
  if all rational points with closed orbit in its closure are infinitesimally rigid in the closure.

## References

* [V. Lafforgue, X. Zhu, *Décomposition au-dessus des paramètres de Langlands
  elliptiques*](https://arxiv.org/abs/1811.07976), §§1, 4 and 7.
* A. Borel, *Linear Algebraic Groups*, 2nd ed., GTM 126, §1.8 and §9.1, for closed orbits.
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

namespace ComoduleAlgebra

omit [Algebra.FiniteType k H] [Algebra.IsGeometricallyReduced k H] hq hx hrig

/-- If the orbit of `q` is dense in `Spec A`, then so is the orbit of a rigid point `r`. -/
private theorem ker_orbitAlgHom_eq_bot_of_rigid {r : A →ₐ[k] k}
    [Module.FaithfullyFlat (orbitAlgHom H r).range H]
    [Algebra.FormallySmooth k (orbitAlgHom H r).range]
    (hq : Function.Injective (orbitAlgHom H q))
    (hrig : ∀ p : A →ₐ[k] k[ε], (TrivSqZeroExt.fstHom k k k).comp p = r →
      ∃ g : H →ₐ[k] k[ε], g.comp (orbitAlgHom H r) = p) :
    RingHom.ker (orbitAlgHom H r : A →+* H) = ⊥ := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨e, he, hidem, hspan⟩ :=
    (exists_mem_coinvariants_ker_orbitAlgHom_eq_span_iff (IsNoetherian.noetherian _)).mpr
      ((orbitAlgHom H r).ker_le_ker_sq_of_forall_exists_comp_eq hrig)
  -- The invariant idempotent `e` is a scalar, because it is constant on the dense orbit.
  have h1 : e = algebraMap k A (q e) := hq <| by
    rw [orbitAlgHom_apply_of_mem_coinvariants q he, AlgHom.commutes]
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp (hidem.map q) with h | h
  · have h2 : (1 : A) ∈ RingHom.ker (r : A →+* k) := ker_orbitAlgHom_le_ker r <| by
      rw [hspan, h1, h, map_zero, sub_zero]
      exact Ideal.mem_span_singleton_self 1
    simp at h2
  · rw [hspan, h1, h, map_one, sub_self, Ideal.span_singleton_eq_bot.mpr rfl]

/-- If a rational point `r` of the closure of the orbit of `q` is infinitesimally rigid in this
closure, then the orbits of `q` and `r` have the same closure. -/
private theorem ker_orbitAlgHom_eq_of_rigid {r : A →ₐ[k] k}
    [Module.FaithfullyFlat (orbitAlgHom H r).range H]
    [Algebra.FormallySmooth k (orbitAlgHom H r).range]
    (hr : RingHom.ker (orbitAlgHom H q : A →+* H) ≤ RingHom.ker (r : A →+* k))
    (hrig : ∀ p : A →ₐ[k] k[ε], (TrivSqZeroExt.fstHom k k k).comp p = r →
      RingHom.ker (orbitAlgHom H q : A →+* H) ≤ RingHom.ker (p : A →+* k[ε]) →
        ∃ g : H →ₐ[k] k[ε], g.comp (orbitAlgHom H r) = p) :
    RingHom.ker (orbitAlgHom H r : A →+* H) = RingHom.ker (orbitAlgHom H q : A →+* H) := by
  -- Pass to the coordinate algebra `A ⧸ J` of the closure of the orbit of `q`.
  set J := RingHom.ker (orbitAlgHom H q : A →+* H)
  have hstab : ∀ a ∈ J, Comodule.coact (R := k) (C := H) a ∈
      J.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] TensorProduct k A H) :=
    fun _ ↦ (orbitAlgHom H q).coact_mem_map_includeLeft_ker (coact_orbitAlgHom q)
  let _ : ComoduleAlgebra k H (A ⧸ J) := quotient J hstab
  let mk : A →ₐ[k] A ⧸ J := Ideal.Quotient.mkₐ k J
  have hmk0 {a : A} : mk a = 0 ↔ a ∈ J := by
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  have hmk : Function.Surjective mk := Ideal.Quotient.mkₐ_surjective k J
  have horb (s : A ⧸ J →ₐ[k] k) : (orbitAlgHom H s).comp mk = orbitAlgHom H (s.comp mk) :=
    orbitAlgHom_comp_of_coact_eq (quotient_coact_mk J hstab) s
  let r' : A ⧸ J →ₐ[k] k := Ideal.Quotient.liftₐ J r fun a ha ↦ RingHom.mem_ker.mp (hr ha)
  let q' : A ⧸ J →ₐ[k] k := Ideal.Quotient.liftₐ J q fun a ha ↦
    RingHom.mem_ker.mp (ker_orbitAlgHom_le_ker q ha)
  have hr' : r'.comp mk = r := Ideal.Quotient.liftₐ_comp _ _ _
  have hq' : q'.comp mk = q := Ideal.Quotient.liftₐ_comp _ _ _
  have hrange : (orbitAlgHom H r').range = (orbitAlgHom H r).range := by
    rw [← hr', ← horb]
    exact SetLike.coe_injective (hmk.range_comp _).symm
  have : Module.FaithfullyFlat (orbitAlgHom H r').range H := by rw [hrange]; infer_instance
  have : Algebra.FormallySmooth k (orbitAlgHom H r').range := by rw [hrange]; infer_instance
  have hinj : Function.Injective (orbitAlgHom H q') := by
    refine (injective_iff_map_eq_zero _).mpr fun b hb ↦ ?_
    obtain ⟨a, rfl⟩ := hmk b
    rw [← AlgHom.comp_apply, horb, hq'] at hb
    exact hmk0.mpr hb
  have hker := ker_orbitAlgHom_eq_bot_of_rigid (r := r') hinj fun p hp ↦ by
    obtain ⟨g, hg⟩ := hrig (p.comp mk) (by rw [← AlgHom.comp_assoc, hp, hr']) fun a ha ↦ by
      rw [RingHom.mem_ker, AlgHom.coe_toRingHom, AlgHom.comp_apply,
        hmk0.mpr ha, map_zero]
    exact ⟨g, (AlgHom.cancel_right hmk).mp (by rw [AlgHom.comp_assoc, horb, hr', hg])⟩
  ext a
  rw [← hr', ← horb, RingHom.mem_ker, AlgHom.coe_toRingHom, AlgHom.comp_apply,
    ← AlgHom.coe_toRingHom, ← RingHom.mem_ker, hker, Ideal.mem_bot, hmk0]

/-- **A criterion for closed orbits by infinitesimal rigidity.** Let `G = Spec H` be a geometrically
reduced affine group of finite type over an algebraically closed field `k`, acting on `X = Spec A`
of finite type, and let `Z` be the closure of the orbit of the rational point `q`. Suppose that for
each rational point `r` of `Z` with closed orbit, every `k[ε]`-valued point of `Z` over `r` is the
translate of `r` by a `k[ε]`-valued point of `G`. Then the orbit of `q` is closed. -/
theorem hasClosedOrbit_of_forall_exists_comp_orbitAlgHom_eq [IsAlgClosed k] [Algebra.FiniteType k H]
    [Algebra.IsGeometricallyReduced k H]
    (hrig : ∀ r : A →ₐ[k] k,
      RingHom.ker (orbitAlgHom H q : A →+* H) ≤ RingHom.ker (r : A →+* k) → HasClosedOrbit H r →
      ∀ p : A →ₐ[k] k[ε], (TrivSqZeroExt.fstHom k k k).comp p = r →
        RingHom.ker (orbitAlgHom H q : A →+* H) ≤ RingHom.ker (p : A →+* k[ε]) →
          ∃ g : H →ₐ[k] k[ε], g.comp (orbitAlgHom H r) = p) : HasClosedOrbit H q := by
  -- The closure of the orbit of `q` contains a closed orbit, say of `r`.
  obtain ⟨y, hy, hyq⟩ := SchemeAction.exists_isClosed_orbit_subset_orbitClosure 𝐆[k, H] q.toSection
  obtain ⟨r, rfl⟩ := AlgHom.toSection_bijective.2 y
  -- The scheme underlying the monoidal unit is by definition `Spec k`.
  let a : (𝟙_ (Over (Spec (CommRingCat.of k)))).left := IsLocalRing.closedPoint k
  have hr := (left_apply_mem_orbitClosure_iff_ker_le q.toUnit_comp_toSection
    r.toUnit_comp_toSection a).mp (hyq (SchemeAction.left_apply_mem_orbit 𝐆[k, H] r.toSection a))
  have := faithfullyFlat_range_orbitAlgHom r.toUnit_comp_toSection hy
  have := smooth_range_orbitAlgHom (H := H) r
  -- Both orbits have the same closure, so `q` lies in the closed orbit of `r`.
  have hq : q.toSection.left a ∈ SchemeAction.orbit 𝐆[k, H] r.toSection := by
    rw [← hy.closure_eq, ← SchemeAction.orbitClosure_def,
      left_apply_mem_orbitClosure_iff_ker_le r.toUnit_comp_toSection q.toUnit_comp_toSection,
      ker_orbitAlgHom_eq_of_rigid hr (hrig r hr ((hasClosedOrbit_iff ..).mpr hy))]
    exact ker_orbitAlgHom_le_ker q
  rw [hasClosedOrbit_iff, SchemeAction.orbit_eq_orbit_of_nonempty_inter 𝐆[k, H] _ _
    ⟨_, SchemeAction.left_apply_mem_orbit 𝐆[k, H] q.toSection a, hq⟩]
  exact hy

end ComoduleAlgebra

end TauCeti
