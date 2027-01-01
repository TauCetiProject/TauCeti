/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RingTheory.Adjoin.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import TauCeti.Algebra.Module.Lattice
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.RingTheory.Adjoin.FG
import TauCeti.Algebra.Algebra.Subalgebra.Lattice
import TauCeti.Algebra.Algebra.Tower
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.BaseChange
import TauCeti.LinearAlgebra.End.Preserving
import TauCeti.LinearAlgebra.End.Restrict

/-!
# Endomorphisms preserving a full lattice

Let `L` be a full `R`-lattice in a `K`-module `V`, and let `f` be a `K`-linear endomorphism of `V`
that restricts to an endomorphism `g` of `L`. In the `K`-basis of `V` extended from an `R`-basis
`b` of `L`, the matrix of `f` is the matrix of `g` in `b`, read in `K`
(`LinearMap.toMatrix_extendOfIsFullLattice`). Hence, when `L` is free, the characteristic
polynomial of `f` is that of `g`, read in `K`
(`LinearMap.charpoly_eq_map_charpoly_of_isFullLattice`). These matrix and characteristic-polynomial
results are in `TauCeti.Algebra.Module.Lattice`. This file proves that over a domain `K` every
eigenvalue of `f` is integral over `R`
(`Module.End.isIntegral_of_hasEigenvalue_of_isFullLattice`). The determinant has the same
property (`LinearMap.det_eq_algebraMap_det_of_isFullLattice`, in
`TauCeti.Algebra.Module.Lattice`).

For `R = ℤ` this is how a lattice stable under an operator makes its eigenvalues algebraic
integers, as in Deligne–Serre's lattice of weight-one modular forms.

More is true of a whole family of operators. Over a Noetherian ring `R`, the `R`-algebra generated
by endomorphisms of `V` that all map a finitely generated `R`-submodule `L` spanning `V` over `K`
into itself is a finite `R`-module (`Module.End.finite_adjoin_of_mapsTo`): evaluation at a finite
generating set of `L` embeds it into finitely many copies of `L`. Over `R = ℤ` such an algebra of
operators is a finitely generated abelian group, as for the Hecke algebra acting on Deligne–Serre's
lattice.

For a commutative algebra `A` acting on `V` through such operators, with `L` free, every
`K`-valued character of `A` vanishing on the kernel of the action has a nonzero joint eigenvector
in `V` (`AlgHom.exists_ne_zero_forall_apply_eq_smul_of_isFullLattice`). This is how a system of
eigenvalues of a Hecke algebra, lifted to characteristic zero, is realised by an eigenform.

## Main results

* `Module.End.isIntegral_of_hasEigenvalue_of_isFullLattice`: its eigenvalues are integral over the
  coefficient ring of the lattice.
* `Module.End.finite_adjoin_of_mapsTo`: operators preserving a finitely generated spanning
  submodule generate an algebra that is finite over a Noetherian coefficient ring.
* `Module.End.finite_adjoin_of_finite`: finitely many endomorphisms of a finite module generate a
  finite algebra, over any coefficient ring.
* `Algebra.finite_adjoin_of_finite_of_smul_mem`: finitely many elements of an algebra acting
  faithfully and `K`-linearly on `V` which preserve a full lattice generate a finite algebra.
* `AlgHom.exists_ne_zero_forall_apply_eq_smul_of_isFullLattice`: a character of a commutative
  algebra acting through operators preserving a free full lattice, vanishing on the kernel of the
  action, has a nonzero joint eigenvector.
-/

public section

open Module Polynomial

section Eigenvalue

variable {R K V : Type*} [CommRing R] [CommRing K] [Algebra R K]
variable [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]

/-- **Eigenvalues of an endomorphism preserving a lattice are integral.** If a `K`-linear
endomorphism `f` of the ambient space, over a domain `K`, restricts to an endomorphism `g` of a free
full lattice `L`, then every eigenvalue of `f` is a root of the monic polynomial `g.charpoly`, so is
integral over `R`. -/
theorem Module.End.isIntegral_of_hasEigenvalue_of_isFullLattice [IsDomain K] {L : Submodule R V}
    [L.IsFullLattice K] [Module.Free R L] {f : Module.End K V} (g : Module.End R L)
    (h : ∀ x : L, f x = g x) {μ : K} (hμ : f.HasEigenvalue μ) : IsIntegral R μ := by
  have := Submodule.IsLattice.finite K L
  have := Module.Finite.of_isFullLattice (A := K) L
  have : Module.Free K V :=
    Module.Free.of_basis ((Module.Free.chooseBasis R L).extendOfIsFullLattice K)
  refine ⟨g.charpoly, g.charpoly_monic, ?_⟩
  rw [eval₂_eq_eval_map, ← LinearMap.charpoly_eq_map_charpoly_of_isFullLattice f g h]
  exact (Module.End.hasEigenvalue_iff_isRoot_charpoly f μ).mp hμ

end Eigenvalue

section Adjoin

variable {R K V : Type*} [CommRing R] [Semiring K] [Algebra R K]
variable [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]

/-- **Operators preserving a lattice generate a finite algebra.** Let `L` be a finitely generated
`R`-submodule of a `K`-module `V` whose `K`-span is `V`, over a Noetherian ring `R`. If every
`K`-linear endomorphism in `s` maps `L` into itself, then the `R`-algebra generated by `s` is a
finite `R`-module. -/
theorem Module.End.finite_adjoin_of_mapsTo [IsNoetherianRing R] {L : Submodule R V} (hL : L.FG)
    (hspan : Submodule.span K (L : Set V) = ⊤) {s : Set (Module.End K V)}
    (hs : ∀ f ∈ s, Set.MapsTo f L L) : Module.Finite R (Algebra.adjoin R s) := by
  have hA (f : Module.End K V) (hf : f ∈ Algebra.adjoin R s) : Set.MapsTo f L L := by
    induction hf using Algebra.adjoin_induction with
    | mem f hf => exact hs f hf
    | algebraMap r => exact fun x hx ↦ by simpa [Module.algebraMap_end_apply] using L.smul_mem r hx
    | add _ _ _ _ hf hg => exact fun x hx ↦ L.add_mem (hf hx) (hg hx)
    | mul _ _ _ _ hf hg => exact fun x hx ↦ hf (hg hx)
  obtain ⟨t, ht⟩ := hL
  have : Module.Finite R L := Module.Finite.iff_fg.mpr ⟨t, ht⟩
  -- evaluation at the finite generating set `t` of `L`
  let φ : Algebra.adjoin R s →ₗ[R] t → L :=
    { toFun f i := ⟨f.val i, hA f.val f.property (ht ▸ Submodule.subset_span i.property)⟩
      map_add' f g := by ext; simp
      map_smul' r f := by ext; simp }
  have hspan' : Submodule.span K (t : Set V) = ⊤ := by
    rw [← Submodule.span_span_of_tower R, ht, hspan]
  refine Module.Finite.of_injective φ fun f g hfg ↦ Subtype.ext <|
    LinearMap.ext_on hspan' fun x hx ↦ ?_
  simpa [φ] using congrArg Subtype.val (congrFun hfg ⟨x, hx⟩)

/-- **Finitely many endomorphisms of a finite module generate a finite algebra**, over any
commutative ring `R`. -/
theorem Module.End.finite_adjoin_of_finite {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] {s : Set (Module.End R M)} (hs : s.Finite) :
    Module.Finite R (Algebra.adjoin R s) := by
  classical
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := R) (M := M)
  have hc (f : Module.End R M) (x : M) : ∃ c : M → R, f x = ∑ y ∈ t, c y • y := by
    have : f x ∈ Submodule.span R (t : Set M) := ht ▸ Submodule.mem_top
    obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 this
    exact ⟨c, hc.symm⟩
  choose c hc using hc
  -- The matrix entries of the elements of `s` generate a noetherian subring `A` of `R`, over which
  -- `Module.End.finite_adjoin_of_mapsTo` applies.
  let e : Finset R := (hs.toFinset ×ˢ t ×ˢ t).image fun p ↦ c p.1 p.2.1 p.2.2
  let A : Subring R := Subring.closure e
  have : IsNoetherianRing A := is_noetherian_subring_closure _ e.finite_toSet
  have hA (f) (hf : f ∈ s) (x) (hx : x ∈ t) (y) (hy : y ∈ t) : c f x y ∈ A :=
    Subring.subset_closure <| Finset.mem_coe.2 <| Finset.mem_image.2
      ⟨(f, x, y), by simp [hf, hx, hy], rfl⟩
  have key : Module.Finite A (Algebra.adjoin A s) := by
    refine Module.End.finite_adjoin_of_mapsTo (K := R) (L := Submodule.span A (t : Set M))
      ⟨t, rfl⟩ (by rw [Submodule.span_span_of_tower, ht]) fun f hf x hx ↦ ?_
    induction hx using Submodule.span_induction with
    | mem x hx =>
      rw [hc f x]
      exact sum_mem fun y hy ↦ Submodule.smul_mem _ (⟨c f x y, hA f hf x hx y hy⟩ : A)
        (Submodule.subset_span hy)
    | zero => simp
    | add x y _ _ hx hy => simpa using add_mem hx hy
    | smul a x _ hx =>
      -- The scalar `a` acts on `M` as an element of `R`.
      rw [Subring.smul_def, map_smul, ← Subring.smul_def]
      exact Submodule.smul_mem _ a hx
  -- Generators of the algebra over `A` also generate the algebra over `R`.
  have hfg := (Module.Finite.iff_fg (N := Subalgebra.toSubmodule (Algebra.adjoin A s))).1 key
  refine (Module.Finite.iff_fg (N := Subalgebra.toSubmodule (Algebra.adjoin R s))).2 ?_
  simpa only [Algebra.adjoin_eq_span, Submodule.span_span_of_tower] using hfg.span (A := R)

/-- **Finitely many ring elements preserving a lattice generate a finite algebra.** Let `A` be an
`R`-algebra acting faithfully and `K`-linearly on a module `V` over an `R`-algebra `K`. If the
elements of a finite subset `s` of `A` map a full lattice `L` of `V` into itself, then the
`R`-algebra generated by `s` is a finite `R`-module. -/
theorem Algebra.finite_adjoin_of_finite_of_smul_mem {R K A V : Type*} [CommRing R] [CommRing K]
    [Algebra R K] [Ring A] [Algebra R A] [AddCommGroup V] [Module R V] [Module K V]
    [IsScalarTower R K V] [Module A V] [IsScalarTower R A V] [SMulCommClass A K V]
    [FaithfulSMul A V]
    (L : Submodule R V) [L.IsFullLattice K] {s : Set A} (hs : s.Finite)
    (h : ∀ a ∈ s, ∀ v ∈ L, a • v ∈ L) : Module.Finite R (Algebra.adjoin R s) := by
  let φ : Algebra.adjoin R s →ₐ[R] Module.End R L :=
    ((Algebra.lsmul R R V).comp (Algebra.adjoin R s).val).restrictEnd L
      fun a _ hv ↦ L.smul_mem_of_mem_adjoin h a.property hv
  have hφv (a : Algebra.adjoin R s) (v : L) : (φ a v : V) = (a : A) • (v : V) :=
    (AlgHom.coe_restrictEnd_apply _ L _ a v).trans (by simp)
  have hφ : Function.Injective φ := by
    intro a b hab
    -- The actions of `a` and `b` are `K`-linear and agree on `L`, which spans `V` over `K`.
    have h : DistribSMul.toLinearMap K V (a : A) = DistribSMul.toLinearMap K V (b : A) :=
      LinearMap.ext_on (Submodule.IsFullLattice.span_eq_top (M := L)) fun v hv ↦ by
        simpa [hφv] using congrArg Subtype.val (LinearMap.congr_fun hab ⟨v, hv⟩)
    exact Subtype.ext <| FaithfulSMul.eq_of_smul_eq_smul (α := V) fun v ↦ LinearMap.congr_fun h v
  have := Submodule.IsLattice.finite K L
  have : Module.Finite R φ.range := by
    rw [← Algebra.map_top, ← Algebra.adjoin_adjoin_coe_preimage, AlgHom.map_adjoin]
    exact Module.End.finite_adjoin_of_finite
      ((hs.preimage Subtype.val_injective.injOn).image φ)
  exact .equiv (AlgEquiv.ofInjective φ hφ).symm.toLinearEquiv

end Adjoin

section Occurrence

open TensorProduct

variable {R K V A : Type*} [CommRing R] [IsNoetherianRing R] [Field K] [Algebra R K]
variable [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V] [CommRing A] [Algebra R A]

/-- **Characters of an algebra preserving a lattice occur.** Let `ρ` be a representation of a
commutative `R`-algebra `A` by `K`-linear endomorphisms of `V`, over a Noetherian ring `R` with an
algebra map to a field `K`, and suppose every `ρ a` maps a free full lattice `L` of `V` into
itself. Then every character `ψ : A → K` vanishing on the kernel of `ρ` has a nonzero joint
eigenvector in `V`: some `v ≠ 0` satisfies `ρ a v = ψ a • v` for every `a`.

The lattice cannot be dropped: `ℤ[√2]` acts on `V = ℂ` with `√2` acting by `√2`, faithfully,
but its character sending `√2` to `-√2` has no eigenvector. -/
theorem AlgHom.exists_ne_zero_forall_apply_eq_smul_of_isFullLattice {L : Submodule R V}
    [Module.Free R L] [L.IsFullLattice K] (ρ : A →ₐ[R] Module.End K V)
    (hρ : ∀ a, ∀ x ∈ L, ρ a x ∈ L) (ψ : A →ₐ[R] K)
    (hψ : RingHom.ker (ρ : A →+* Module.End K V) ≤ RingHom.ker (ψ : A →+* K)) :
    ∃ v : V, v ≠ 0 ∧ ∀ a, ρ a v = ψ a • v := by
  -- `A` acts on the lattice `L` through the restriction `σ` of `ρ`.
  let σ : A →ₐ[R] Module.End R L :=
    (Submodule.endPreservingRestrictHom K L).comp
      (ρ.codRestrict (L.endPreserving K) fun a ↦ (Submodule.mem_endPreserving K).2 (hρ a))
  have hσ (a : A) (x : L) : (σ a x : V) = ρ a x := by simp [σ]
  let _ : Module A L := Module.compHom L σ.toRingHom
  have := σ.isScalarTower_compHom (M := L)
  have hls : Algebra.lsmul R R L = σ := σ.lsmul_compHom
  have := Submodule.IsLattice.finite K L
  -- `A` acts on `L` with kernel that of `ρ`, since `L` spans `V` over `K`.
  have hann : Module.annihilator A L ≤ RingHom.ker (ψ : A →+* K) := by
    refine fun a ha ↦ hψ ((RingHom.mem_ker).2 ?_)
    refine LinearMap.ext_on (Submodule.IsFullLattice.span_eq_top (M := L)) fun x hx ↦ ?_
    -- `a` kills `L`, and it acts on `L` through `σ`.
    have h0 : σ a ⟨x, hx⟩ = 0 := by
      rw [← hls, Algebra.lsmul_coe]
      exact Module.mem_annihilator.1 ha ⟨x, hx⟩
    rw [RingHom.coe_coe, LinearMap.zero_apply, ← hσ a ⟨x, hx⟩, h0, ZeroMemClass.coe_zero]
  obtain ⟨v, hv0, hv⟩ :=
    ψ.exists_ne_zero_forall_baseChange_eq_smul_of_annihilator_le_of_isNoetherian (L := L) hann
  -- The rationalization `K ⊗[R] L ≃ V` carries the action on `K ⊗[R] L` to `ρ`.
  let e := Submodule.rationalizationEquiv (K := K) L
  have he (a : A) (w : K ⊗[R] L) :
      e ((Algebra.lsmul R R L a).baseChange K w) = ρ a (e w) := by
    induction w using TensorProduct.inductionOn with
    | tmul c x => simp [e, hls, hσ]
    | add w w' hw hw' => simp only [map_add, hw, hw']
  refine ⟨e v, (LinearEquiv.map_ne_zero_iff e).2 hv0, fun a ↦ ?_⟩
  rw [← he, hv, map_smul]

end Occurrence
