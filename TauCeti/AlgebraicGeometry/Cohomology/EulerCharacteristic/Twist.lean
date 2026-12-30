/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Topology.KrullDimension
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic.Length
public import TauCeti.AlgebraicGeometry.LineBundle.Class
public import TauCeti.AlgebraicGeometry.LineBundle.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import TauCeti.RingTheory.MvPolynomial.Evaluation.IntegerLattice
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Tensor
import TauCeti.Algebra.MvPolynomial.Equiv
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Cohomology.QuasiSeparated
import TauCeti.AlgebraicGeometry.LineBundle.Dual
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Instances
import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.Noetherian
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Extension.Roof
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.SupportedKernel.Coherent
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula
import TauCeti.RingTheory.Artinian.FiniteLength
import TauCeti.Topology.KrullDimension.Basic
import TauCeti.Topology.KrullDimension.Irreducible

/-!
# The Euler characteristic of twists of a coherent sheaf is a numerical polynomial

Let `X` be a proper scheme over a field `k`, `M` a coherent `𝒪_X`-module and `a₁, …, aᵣ` classes of
line bundles on `X`. Snapper's theorem says that

`(n₁, …, nᵣ) ↦ χ(X, M ⊗ a₁^{n₁} ⊗ ⋯ ⊗ aᵣ^{nᵣ})`

is a polynomial with rational coefficients, of total degree at most the dimension of the support
of `M`, on all of `ℤʳ`, negative exponents included.

The proof is a Noetherian induction on a closed subset `T` containing the support of `M`. If `T`
is a union of two smaller closed subsets, `M` is an extension of a coherent module supported in one
by a coherent module supported in the other. If `T` is irreducible, a line bundle `L` is trivial
near a point of `T`, so there are a coherent module `H` and morphisms `M ← H → M ⊗ L` that are
isomorphisms near that point. Their kernels and cokernels are supported in proper closed subsets of
`T`, of smaller dimension, so the difference of the Euler characteristics of the twists of `M ⊗ L`
and of `M` is a polynomial of smaller degree by induction. A function on `ℤʳ` whose differences in
all coordinate directions are polynomials is itself a polynomial, of degree at most one more. This
replaces the rational sections of `L`, and the reduction to integral schemes, by the module `H`.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.twistedEulerChar k M c`: the Euler characteristic
  `χ(X, M ⊗ c)` of the twist of a module by the class `c` of a line bundle.
* `AlgebraicGeometry.Scheme.Modules.twistedEulerChar_eq_add`: additivity on short exact sequences
  of coherent modules.
* `AlgebraicGeometry.Scheme.Modules.twistedEulerChar_pullback_of_isPullback`: extension of the
  ground field preserves the Euler characteristics of the twists of a quasi-coherent module.
* `AlgebraicGeometry.Scheme.Modules.exists_mvPolynomial_eval_eq_twistedEulerChar`: Snapper's
  theorem.
* `AlgebraicGeometry.Scheme.Modules.exists_polynomial_eval_eq_twistedEulerChar`: Snapper's theorem
  for the twists by the powers of a single class.
* `AlgebraicGeometry.Scheme.Hom.twistedEulerChar_pushforward`: the twists of the direct image
  along a closed immersion `i` are the twists by the classes pulled back along `i`;
  `AlgebraicGeometry.Scheme.Hom.twistedEulerChar_pushforward_of_isAffineHom` is the same for the
  direct image of a quasi-coherent module along an affine morphism.

## References

* [The Stacks Project, Lemma 33.45.1, Tag 0BEM](https://stacks.math.columbia.edu/tag/0BEM).
-/

public section

open CategoryTheory Limits MonoidalCategory TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

noncomputable section

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- The Euler characteristic `χ(X, M ⊗ c)` of the twist of an `𝒪_X`-module `M` by the class `c` of
a line bundle. It is the alternating sum of the dimensions of the cohomology when these are finite
and vanish in large degrees, in particular for coherent `M` on a proper scheme over `k`; see
`AlgebraicGeometry.Scheme.Modules.lengthEulerChar` for its value in general. -/
def twistedEulerChar (M : X.Modules) (c : LineBundleClass X) : ℤ :=
  LineBundleClass.lift (fun L ↦ lengthEulerChar k (M ⊗ L.obj))
    (fun _ _ ⟨e⟩ ↦ lengthEulerChar_congr k (whiskerLeftIso M e)) c

@[simp]
theorem twistedEulerChar_mk (M : X.Modules) (L : InvertibleSheaf X) :
    twistedEulerChar k M (.mk L) = lengthEulerChar k (M ⊗ L.obj) :=
  LineBundleClass.lift_mk L

variable {k} in
/-- Isomorphic modules have twists with the same Euler characteristic. -/
theorem twistedEulerChar_congr {M N : X.Modules} (e : M ≅ N) (c : LineBundleClass X) :
    twistedEulerChar k M c = twistedEulerChar k N c := by
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective c
  rw [twistedEulerChar_mk, twistedEulerChar_mk]
  exact lengthEulerChar_congr k (whiskerRightIso e L.obj)

@[simp]
theorem twistedEulerChar_one (M : X.Modules) :
    twistedEulerChar k M 1 = lengthEulerChar k M := by
  rw [← LineBundleClass.mk_trivial, twistedEulerChar_mk]
  exact lengthEulerChar_congr k (whiskerLeftIso M (InvertibleSheaf.trivialObjIsoUnit X) ≪≫ ρ_ M)

/-- The twist of the structure sheaf by the class of `L` has the Euler characteristic of `L`. -/
theorem twistedEulerChar_trivial_mk (L : InvertibleSheaf X) :
    twistedEulerChar k (InvertibleSheaf.trivial X).obj (.mk L) = lengthEulerChar k L.obj := by
  rw [twistedEulerChar_mk]
  exact lengthEulerChar_congr k
    (whiskerRightIso (InvertibleSheaf.trivialObjIsoUnit X) L.obj ≪≫ λ_ L.obj)

/-- If the cohomology of every line bundle on `X` vanishes in degrees at least `n`, the twist of the
structure sheaf by a line-bundle class has the Euler characteristic of the class truncated at `n`.
-/
theorem twistedEulerChar_trivial_eq_eulerCharBelow {n : ℕ}
    (h : ∀ (L : InvertibleSheaf X) (i : ℕ), n ≤ i → Subsingleton (Cohomology L.obj i))
    (c : LineBundleClass X) :
    twistedEulerChar k (InvertibleSheaf.trivial X).obj c =
      LineBundleClass.eulerCharBelow k c n := by
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective c
  rw [twistedEulerChar_trivial_mk, LineBundleClass.eulerCharBelow_mk]
  exact lengthEulerChar_eq_eulerCharBelow k L.obj (h L)

/-- Twisting `M ⊗ L` by a class `c` is twisting `M` by the product of the class of `L` and `c`. -/
theorem twistedEulerChar_tensor (M : X.Modules) (L : InvertibleSheaf X) (c : LineBundleClass X) :
    twistedEulerChar k (M ⊗ L.obj) c = twistedEulerChar k M (.mk L * c) := by
  obtain ⟨K, rfl⟩ := LineBundleClass.mk_surjective c
  rw [← LineBundleClass.mk_tensorProduct, twistedEulerChar_mk, twistedEulerChar_mk]
  exact lengthEulerChar_congr k
    (α_ _ _ _ ≪≫ whiskerLeftIso M (InvertibleSheaf.tensorProductObjIso L K).symm)

/-- **Twists of a free sheaf.** For a finite type `I`, the twist of the free sheaf `𝒪_X^I` by a
class `c` has `|I|` times the Euler characteristic of the twist of `𝒪_X`, with no finiteness
hypothesis. -/
theorem twistedEulerChar_free (I : Type u) [Fintype I] (c : LineBundleClass X) :
    twistedEulerChar k (FiniteLocallyFreeSheaf.free X I).obj c =
      Fintype.card I * twistedEulerChar k (InvertibleSheaf.trivial X).obj c := by
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective c
  have : HasFiniteBiproducts X.Modules := Abelian.hasFiniteBiproducts
  have : HasBiproduct (C := X.Modules) fun _ : I ↦ L.obj := HasBiproduct.of_hasCoproduct _
  -- `𝒪_X^I ⊗ L ≅ L ⊗ 𝒪_X^I ≅ ⨁_I L`; `X.ringCatSheaf` and
  -- `TauCeti.SheafOfModules.ringCatSheaf X.sheaf` are definitionally equal.
  let e : (FiniteLocallyFreeSheaf.free X I).obj ⊗ L.obj ≅
      biproduct (C := X.Modules) fun _ : I ↦ L.obj :=
    β_ _ _ ≪≫ (L.obj.biproductConstIsoTensorFree (R := X.sheaf) I).symm
  rw [twistedEulerChar_trivial_mk]
  exact (twistedEulerChar_mk k _ L).trans
    ((lengthEulerChar_congr k e).trans (lengthEulerChar_biproduct_const k L.obj I))

/-- A zero module has twists of Euler characteristic zero. -/
theorem twistedEulerChar_of_isZero {M : X.Modules} (hM : IsZero M) (c : LineBundleClass X) :
    twistedEulerChar k M c = 0 := by
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective c
  have (i : ℕ) : Subsingleton (Cohomology (M ⊗ L.obj) i) :=
    subsingleton_cohomology_of_isZero ((tensorRight L.obj).map_isZero hM) i
  rw [twistedEulerChar_mk, lengthEulerChar_eq_sum_range k _ (n := 0) fun i _ ↦ this i,
    Finset.sum_range_zero]

section BaseChange

variable {k} {K : Type u} [Field K] [Algebra k K] {Y : Scheme.{u}} [Y.Over (Spec (.of K))]
  {g : Y ⟶ X} (H : IsPullback g (Y ↘ Spec (.of K)) (X ↘ Spec (.of k))
    (Spec.map (CommRingCat.ofHom (algebraMap k K)))) [CompactSpace X] [QuasiSeparatedSpace X]

include H in
/-- **Extension of the ground field** preserves the Euler characteristic of the twist of a
quasi-coherent module by a line-bundle class, on a quasi-compact quasi-separated scheme, for
instance a proper one. -/
theorem twistedEulerChar_pullback_of_isPullback (M : X.Modules) [M.IsQuasicoherent]
    (c : LineBundleClass X) :
    twistedEulerChar K ((pullback g).obj M) (LineBundleClass.pullback g c) =
      twistedEulerChar k M c := by
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective c
  -- `Y` is affine over `X`, so one bound on the degrees of nonzero cohomology serves both.
  have : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
  obtain ⟨b, hb⟩ := exists_subsingleton_cohomology_of_isAffineHom X
  -- Pullback commutes with the twist, and flat base change compares the cohomology.
  let e : (pullback g).obj M ⊗ ((InvertibleSheaf.pullback g).obj L).obj ≅
      (pullback g).obj (M ⊗ L.obj) :=
    whiskerLeftIso _ (eqToIso (InvertibleSheaf.pullback_obj_obj g L)) ≪≫
      (asIso (Functor.OplaxMonoidal.δ (pullback g) M L.obj)).symm
  rw [LineBundleClass.pullback_mk, twistedEulerChar_mk, twistedEulerChar_mk,
    lengthEulerChar_congr K e,
    lengthEulerChar_eq_eulerCharBelow K _ (n := b) fun i hi ↦ hb g _ i hi,
    lengthEulerChar_eq_eulerCharBelow k _ (n := b) fun i hi ↦ hb (𝟙 X) _ i hi,
    eulerCharBelow_pullback_eq_of_isPullback H]

include H in
/-- **Extension of the ground field** preserves the Euler characteristic of a line-bundle class on a
quasi-compact quasi-separated scheme, for instance a proper one. -/
theorem twistedEulerChar_trivial_pullback_of_isPullback (c : LineBundleClass X) :
    twistedEulerChar K (InvertibleSheaf.trivial Y).obj (LineBundleClass.pullback g c) =
      twistedEulerChar k (InvertibleSheaf.trivial X).obj c := by
  rw [← twistedEulerChar_congr (InvertibleSheaf.pullbackTrivialObjIso g),
    twistedEulerChar_pullback_of_isPullback H]

end BaseChange

variable [IsProper (X ↘ Spec (.of k))]

/-- **Additivity of the Euler characteristic of twists.** On a proper scheme over a field, the
Euler characteristic of the twist by a fixed line-bundle class is additive on short exact sequences
of coherent modules. -/
theorem twistedEulerChar_eq_add {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₁.IsFinitePresentation] [S.X₂.IsFinitePresentation] (c : LineBundleClass X) :
    twistedEulerChar k S.X₂ c = twistedEulerChar k S.X₁ c + twistedEulerChar k S.X₃ c := by
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective c
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have : (tensorRight L.obj).IsEquivalence := by
    rw [← InvertibleSheaf.tensorRightDualEquivalence_inverse]
    infer_instance
  have hfin (M : X.Modules) [M.IsFinitePresentation] (i : ℕ) :
      IsFiniteLength k (Cohomology (M ⊗ L.obj) i) := by
    have := finite_cohomology_of_isProper k (M ⊗ L.obj) i
    exact TauCeti.isFiniteLength_of_finite k _
  obtain ⟨n, hn⟩ := exists_subsingleton_cohomology X
  simp only [twistedEulerChar_mk]
  exact lengthEulerChar_eq_add k (hS.map_of_exact (tensorRight L.obj)) (hfin S.X₁) (hfin S.X₂)
    (n := n) (hn (S.X₁ ⊗ L.obj)) (hn (S.X₂ ⊗ L.obj))

/-- For a morphism `φ : M ⟶ N` of coherent modules, the Euler characteristics of the twists of `M`
and `N` differ by those of the kernel and the cokernel of `φ`. -/
theorem twistedEulerChar_add_cokernel {M N : X.Modules} [M.IsFinitePresentation]
    [N.IsFinitePresentation] (φ : M ⟶ N) (c : LineBundleClass X) :
    twistedEulerChar k M c + twistedEulerChar k (cokernel φ) c =
      twistedEulerChar k N c + twistedEulerChar k (kernel φ) c := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have : (image φ).IsFinitePresentation :=
    (isPseudoCoherent_of_isLocallyNoetherian (image φ)).isFinitePresentation
  -- `0 → ker φ → M → im φ → 0` and `0 → im φ → N → coker φ → 0` are short exact.
  have h₁ := twistedEulerChar_eq_add k (ShortComplex.exact_kernel φ).shortExact_factorThruImage c
  have h₂ := twistedEulerChar_eq_add k (ShortComplex.shortExact_image_ι_cokernel_π φ) c
  dsimp only at h₁ h₂
  linarith

/-! ### Snapper's theorem -/

/-- The function `n ↦ χ(X, M ⊗ ∏ᵢ aᵢ^{nᵢ})` on `ℤ^ι`, with values in `ℚ`. -/
private def twistFunction {ι : Type*} [Fintype ι] (M : X.Modules) (a : ι → LineBundleClass X)
    (v : ι → ℤ) : ℚ :=
  twistedEulerChar k M (∏ i, a i ^ v i)

/-- The difference of the twists of `M` in the `i`-th direction, computed from morphisms from a
third module `H` to `M` and to its twist by `aᵢ`. -/
private theorem twistFunction_sub_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → LineBundleClass X) {i : ι} {M H : X.Modules} [M.IsFinitePresentation]
    [H.IsFinitePresentation] {L : InvertibleSheaf X} (hL : .mk L = a i) (f : H ⟶ M)
    (g : H ⟶ M ⊗ L.obj) :
    (fun v ↦ twistFunction k M a (v + Pi.single i 1) - twistFunction k M a v) =
      twistFunction k (cokernel g) a - twistFunction k (kernel g) a -
        (twistFunction k (cokernel f) a - twistFunction k (kernel f) a) := by
  ext v
  have hprod : ∏ j, a j ^ (v + Pi.single i 1 : ι → ℤ) j = .mk L * ∏ j, a j ^ v j := by
    simp_rw [Pi.add_apply, zpow_add, Finset.prod_mul_distrib]
    rw [mul_comm, hL, Fintype.prod_eq_single (f := fun j ↦ a j ^ (Pi.single i 1 : ι → ℤ) j) i
      fun j hj ↦ by rw [Pi.single_eq_of_ne hj, zpow_zero], Pi.single_eq_same, zpow_one]
  have h₁ := twistedEulerChar_add_cokernel k g (∏ j, a j ^ v j)
  have h₂ := twistedEulerChar_add_cokernel k f (∏ j, a j ^ v j)
  rw [twistedEulerChar_tensor, ← hprod] at h₁
  simp only [twistFunction, Pi.sub_apply]
  have h₁' := congrArg (Int.cast (R := ℚ)) h₁
  have h₂' := congrArg (Int.cast (R := ℚ)) h₂
  push_cast at h₁' h₂'
  linarith

/-- The step of the induction of Snapper's theorem at a point `ξ` of a set `T`: if the twists of
the coherent modules supported in `T` with vanishing stalk at `ξ` are polynomials of degree less
than `n`, then so are the differences of the twists of a coherent module supported in `T`. -/
private theorem twistFunction_sub_mem [IsNoetherian X] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → LineBundleClass X) (M : X.Modules) [M.IsFinitePresentation] (T : Set X) (ξ : X)
    (hM : {x : X | Nontrivial (M.presheaf.stalk x)} ⊆ T) {n : ℕ}
    (hsmall : ∀ (E : X.Modules) [E.IsFinitePresentation],
      {x : X | Nontrivial (E.presheaf.stalk x)} ⊆ T → Subsingleton (E.presheaf.stalk ξ) →
        twistFunction k E a ∈ polynomialFunctionLT ι n) (i : ι) :
    (fun v ↦ twistFunction k M a (v + Pi.single i 1) - twistFunction k M a v) ∈
      polynomialFunctionLT ι n := by
  obtain ⟨L, hL⟩ := LineBundleClass.mk_surjective (a i)
  obtain ⟨U, hξU, ⟨e⟩⟩ := exists_restrict_iso_tensor M L ξ
  obtain ⟨H, _, f, g, -, hfg, hH⟩ := exists_roof_of_restrict_iso U.ι e
  obtain ⟨hf, hg⟩ := hfg ξ (by simpa using hξU)
  have hML : {x : X | Nontrivial ((M ⊗ L.obj).presheaf.stalk x)} ⊆ T :=
    (setOf_nontrivial_stalk_tensor M L).le.trans hM
  have hHT : {x : X | Nontrivial (H.presheaf.stalk x)} ⊆ T := fun y hy ↦
    (hH y hy).elim (fun h ↦ hM h) fun h ↦ hML h
  rw [twistFunction_sub_eq k a hL f g]
  refine Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) (Submodule.sub_mem _ ?_ ?_)
  · exact hsmall _ ((cokernel.π g).setOf_nontrivial_stalk_subset_of_epi.trans hML)
      (g.subsingleton_stalk_cokernel_of_surjective_stalkₗ hg.2)
  · exact hsmall _ ((kernel.ι g).setOf_nontrivial_stalk_subset_of_mono.trans hHT)
      (g.subsingleton_stalk_kernel_of_injective_stalkₗ hg.1)
  · exact hsmall _ ((cokernel.π f).setOf_nontrivial_stalk_subset_of_epi.trans hM)
      (f.subsingleton_stalk_cokernel_of_surjective_stalkₗ hf.2)
  · exact hsmall _ ((kernel.ι f).setOf_nontrivial_stalk_subset_of_mono.trans hHT)
      (f.subsingleton_stalk_kernel_of_injective_stalkₗ hf.1)

/-- Snapper's theorem, for modules supported in a closed subset of dimension less than `n`. -/
private theorem twistFunction_mem {ι : Type*} [Fintype ι] (a : ι → LineBundleClass X)
    (T : Closeds X) (M : X.Modules) [M.IsFinitePresentation]
    (hM : {x : X | Nontrivial (M.presheaf.stalk x)} ⊆ T) (n : ℕ)
    (hn : topologicalKrullDim T < n) : twistFunction k M a ∈ polynomialFunctionLT ι n := by
  classical
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  induction T using WellFoundedLT.induction generalizing M n with | _ T ih => ?_
  rcases (T : Set X).eq_empty_or_nonempty with hT | hT
  · have hM0 : IsZero M := (isZero_iff_forall_subsingleton_stalk M).mpr fun x ↦ by
      by_contra h
      simpa [hT] using hM (not_subsingleton_iff_nontrivial.mp h)
    have : twistFunction k M a = 0 := _root_.funext fun v ↦ by
      simp [twistFunction, twistedEulerChar_of_isZero k hM0]
    rw [this]
    exact Submodule.zero_mem _
  by_cases hirr : IsPreirreducible (T : Set X)
  · -- `T` is irreducible: compare the twists of `M ⊗ aᵢ` and of `M`.
    obtain ⟨ξ, hξ⟩ := hT
    have hpos : (0 : WithBot ℕ∞) ≤ topologicalKrullDim T :=
      topologicalKrullDim_nonneg_iff.mpr ⟨⟨ξ, hξ⟩⟩
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero fun h ↦ by
      subst h
      exact absurd (hpos.trans_lt hn) (lt_irrefl _)
    -- Coherent modules supported in `T` whose stalk at `ξ` vanishes have smaller support.
    have hsmall (E : X.Modules) [E.IsFinitePresentation]
        (hE : {x : X | Nontrivial (E.presheaf.stalk x)} ⊆ T)
        (hξE : Subsingleton (E.presheaf.stalk ξ)) :
        twistFunction k E a ∈ polynomialFunctionLT ι n := by
      let T' : Closeds X := ⟨_, E.isClosed_setOf_nontrivial_stalk fun U ↦
        E.finite_sections_of_isAffineOpen U U.property⟩
      have hξT' : ξ ∉ T' := not_nontrivial_iff_subsingleton.mpr hξE
      have hlt : T' < T := lt_of_le_of_ne hE fun h ↦ hξT' (h ▸ hξ)
      have hdim := IsIrreducible.topologicalKrullDim_add_one_le ⟨⟨ξ, hξ⟩, hirr⟩ T'.isClosed
        (SetLike.coe_ssubset_coe.mpr hlt)
      exact ih T' hlt E le_rfl n
        (lt_of_add_lt_add_right (hdim.trans_lt (hn.trans_eq (Nat.cast_succ n))))
    exact mem_polynomialFunctionLT_succ_of_forall_sub_mem
      (twistFunction_sub_mem k a M (T : Set X) ξ hM hsmall)
  · -- `T` is a union of two smaller closed subsets.
    obtain ⟨T₁, T₂, h₁, h₂, hT₁₂⟩ :
        ∃ T₁ T₂ : Closeds X, T₁ < T ∧ T₂ < T ∧ (T : Set X) ⊆ T₁ ∪ T₂ := by
      rw [isPreirreducible_iff_isClosed_union_isClosed] at hirr
      push Not at hirr
      obtain ⟨Z₁, Z₂, hZ₁, hZ₂, hT, h₁, h₂⟩ := hirr
      exact ⟨T ⊓ ⟨Z₁, hZ₁⟩, T ⊓ ⟨Z₂, hZ₂⟩, inf_lt_left.mpr h₁, inf_lt_left.mpr h₂, fun x hx ↦
        (hT hx).imp (⟨hx, ·⟩) (⟨hx, ·⟩)⟩
    have hdim {T' : Closeds X} (h : T' < T) : topologicalKrullDim T' < n :=
      (Topology.IsEmbedding.inclusion h.le).isInducing.topologicalKrullDim_le.trans_lt hn
    obtain ⟨S, hS, rfl, _, _, hS₁, hS₃⟩ :=
      exists_shortExact_of_support_subset_union M (hM.trans hT₁₂)
    have : twistFunction k S.X₂ a = twistFunction k S.X₁ a + twistFunction k S.X₃ a :=
      _root_.funext fun v ↦ by simp [twistFunction, twistedEulerChar_eq_add k hS]
    rw [this]
    exact Submodule.add_mem _ (ih T₂ h₂ S.X₁ hS₁ n (hdim h₂)) (ih T₁ h₁ S.X₃ hS₃ n (hdim h₁))

/-- **Snapper's theorem.** Let `X` be a proper scheme over a field `k`, `M` a coherent
`𝒪_X`-module whose support has dimension at most `n`, and `a` a finite family of classes of line
bundles on `X`. Then the Euler characteristic of `M ⊗ ∏ᵢ aᵢ^{vᵢ}` is the value at `v` of a
polynomial with rational coefficients of total degree at most `n`, for every `v ∈ ℤ^ι`. -/
@[stacks 0BEM]
theorem exists_mvPolynomial_eval_eq_twistedEulerChar {ι : Type*} [Fintype ι] (M : X.Modules)
    [M.IsFinitePresentation] (a : ι → LineBundleClass X) {n : ℕ}
    (hn : topologicalKrullDim {x : X | Nontrivial (M.presheaf.stalk x)} ≤ n) :
    ∃ p : MvPolynomial ι ℚ, p.totalDegree ≤ n ∧
      ∀ v : ι → ℤ, p.eval (fun i ↦ (v i : ℚ)) = twistedEulerChar k M (∏ i, a i ^ v i) := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  obtain ⟨p, hp, hpv⟩ := mem_polynomialFunctionLT_succ_iff.mp <| twistFunction_mem k a
    ⟨_, M.isClosed_setOf_nontrivial_stalk fun U ↦ M.finite_sections_of_isAffineOpen U U.property⟩ M
      le_rfl (n + 1) (hn.trans_lt (by exact_mod_cast n.lt_succ_self))
  exact ⟨p, hp, fun v ↦ (latticeEval_apply p v).symm.trans (congrFun hpv v)⟩

/-- **Snapper's theorem in one variable.** Let `X` be a proper scheme over a field `k`, `M` a
coherent `𝒪_X`-module whose support has dimension at most `n`, and `a` the class of a line bundle on
`X`. Then `χ(X, M ⊗ aᵛ)` is the value at `v` of a polynomial with rational coefficients of degree at
most `n`, for every `v ∈ ℤ`. -/
@[stacks 0BEM]
theorem exists_polynomial_eval_eq_twistedEulerChar (M : X.Modules) [M.IsFinitePresentation]
    (a : LineBundleClass X) {n : ℕ}
    (hn : topologicalKrullDim {x : X | Nontrivial (M.presheaf.stalk x)} ≤ n) :
    ∃ p : Polynomial ℚ, p.natDegree ≤ n ∧
      ∀ v : ℤ, p.eval (v : ℚ) = twistedEulerChar k M (a ^ v) := by
  obtain ⟨p, hp, hpv⟩ := exists_mvPolynomial_eval_eq_twistedEulerChar k M (fun _ : Unit ↦ a) hn
  refine ⟨MvPolynomial.uniqueAlgEquiv ℚ Unit p, ?_, fun v ↦ ?_⟩
  · simpa only [mul_one, MvPolynomial.aeval_def, Polynomial.algebraMap_eq,
      MvPolynomial.uniqueAlgEquiv_apply] using MvPolynomial.aeval_natDegree_le p hp
        (fun _ ↦ Polynomial.X) fun _ ↦ Polynomial.natDegree_X_le
  · have h := hpv fun _ ↦ v
    rw [Fintype.prod_unique] at h
    rw [← h]
    exact MvPolynomial.eval_uniqueAlgEquiv (fun _ : Unit ↦ (v : ℚ)) p

end

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

variable (k : Type u) [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]
  [Y.Over (Spec (.of k))] (i : X ⟶ Y) [IsClosedImmersion i] [i.IsOver (Spec (.of k))]

omit [X.Over (Spec (.of k))] in
/-- **Twists of a direct image.** For any morphism `f : X ⟶ Y` and line bundle `L` on `Y`, the
projection formula `f_* M ⊗ L ≅ f_* (M ⊗ f^* L)` identifies the Euler characteristic of the twist of
`f_* M` by the class of `L` with that of the direct image of the twist of `M` by `f^* L`. -/
theorem twistedEulerChar_pushforward_mk (f : X ⟶ Y) (M : X.Modules) (L : InvertibleSheaf Y) :
    Modules.twistedEulerChar k ((Modules.pushforward f).obj M) (.mk L) =
      Modules.lengthEulerChar k
        ((Modules.pushforward f).obj (M ⊗ ((InvertibleSheaf.pullback f).obj L).obj)) := by
  rw [Modules.twistedEulerChar_mk]
  exact Modules.lengthEulerChar_congr k
    (f.pushforwardTensorPullbackIso M ((InvertibleSheaf.toFiniteLocallyFree Y).obj L) ≪≫
      (Modules.pushforward f).mapIso
        (whiskerLeftIso M (eqToIso (InvertibleSheaf.pullback_obj_obj f L).symm)))

/-- **Twists along a closed immersion.** For a closed immersion `i : X ⟶ Y` over a field, the
Euler characteristic of the twist of `i_* M` by a class `c` on `Y` is that of the twist of `M` by
the pullback of `c`. -/
@[simp]
theorem twistedEulerChar_pushforward (M : X.Modules) (c : LineBundleClass Y) :
    Modules.twistedEulerChar k ((Modules.pushforward i).obj M) c =
      Modules.twistedEulerChar k M (LineBundleClass.pullback i c) := by
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective c
  rw [twistedEulerChar_pushforward_mk, i.lengthEulerChar_pushforward k, LineBundleClass.pullback_mk,
    Modules.twistedEulerChar_mk]

/-- **Twists along an affine morphism.** For an affine morphism `f : X ⟶ Y` over a field and a
quasi-coherent module `M` on `X`, the Euler characteristic of the twist of `f_* M` by a class `c` on
`Y` is that of the twist of `M` by the pullback of `c`. -/
@[simp]
theorem twistedEulerChar_pushforward_of_isAffineHom (f : X ⟶ Y) [IsAffineHom f]
    [f.IsOver (Spec (.of k))] (M : X.Modules) [M.IsQuasicoherent] (c : LineBundleClass Y) :
    Modules.twistedEulerChar k ((Modules.pushforward f).obj M) c =
      Modules.twistedEulerChar k M (LineBundleClass.pullback f c) := by
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective c
  rw [twistedEulerChar_pushforward_mk, f.lengthEulerChar_pushforward_of_isAffineHom k,
    LineBundleClass.pullback_mk, Modules.twistedEulerChar_mk]

end AlgebraicGeometry.Scheme.Hom
