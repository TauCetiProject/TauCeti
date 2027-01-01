/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Linear
public import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.Algebra.Homology.Homotopy
import TauCeti.Algebra.Homology.Linear

/-!
# Null-homotopies of scalars on bounded complexes of projectives

Let `K` be a cochain complex of projective objects in an abelian category, concentrated in the
degrees `[a, b]`. If `f : K ⟶ L` vanishes above a degree `c` and `g : L ⟶ M` is zero on homology in
degree `c`, then `f ≫ g` is homotopic to a morphism vanishing in degrees `≥ c`
(`CochainComplex.exists_homotopy_comp_of_homologyMap_eq_zero`). Descending from `b` to `a`, a
composite of more than `b - a` morphisms which are zero on homology is null-homotopic; this is the
argument of the ghost lemma.

It is used here for multiplication by scalars. If an ideal `I` of a commutative semiring `R` kills
the homology of `K` in an `R`-linear abelian category, then every element of `I ^ n` with
`b < a + n` is null-homotopic on `K`
(`CochainComplex.nonempty_homotopy_smul_id_zero_of_mem_pow`). A homotopy is preserved by additive
functors, whereas the vanishing of `I` on homology is not. For complexes of modules it follows that,
after any extension of scalars, the elements of `I ^ n` still carry cycles to boundaries
(`CochainComplex.exists_baseChange_d_eq_smul`).

## References

* J. D. Christensen, *Ideals in triangulated categories: phantoms, ghosts and skeleta*, Adv. Math.
  136 (1998), 284–339, for the ghost lemma.
-/

public section

open CategoryTheory Limits

universe v u

namespace CochainComplex

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] {K L M : CochainComplex C ℤ}

/-- **One step of the ghost lemma.** Let `f : K ⟶ L` vanish in degrees `> c`, let `K.X c` be
projective, and let `g : L ⟶ M` be zero on homology in degree `c`. Then `f ≫ g` is homotopic to a
morphism which vanishes in degrees `≥ c`. -/
theorem exists_homotopy_comp_of_homologyMap_eq_zero (f : K ⟶ L) (g : L ⟶ M) (c : ℤ)
    [Projective (K.X c)] (hf : ∀ i, c < i → f.f i = 0)
    (hg : HomologicalComplex.homologyMap g c = 0) :
    ∃ f' : K ⟶ M, Nonempty (Homotopy (f ≫ g) f') ∧ ∀ i, c ≤ i → f'.f i = 0 := by
  -- `f` maps `K.X c` to cycles, and `g` maps cycles of degree `c` to boundaries, so that `f ≫ g`
  -- lifts in degree `c` along the differential of `M`
  have hz : f.f c ≫ L.d c (c + 1) = 0 := by rw [f.comm, hf _ (by lia), comp_zero]
  let z : K.X c ⟶ L.cycles c := L.liftCycles (f.f c) (c + 1) (by simp) hz
  have hex := ShortComplex.exact_of_g_is_cokernel
    (ShortComplex.mk _ _ (M.toCycles_comp_homologyπ (c - 1) c))
    (M.homologyIsCokernel (c - 1) c (by simp))
  have hzg : (z ≫ HomologicalComplex.cyclesMap g c) ≫ M.homologyπ c = 0 := by
    rw [Category.assoc, ← HomologicalComplex.homologyπ_naturality, hg, comp_zero, comp_zero]
  let l : K.X c ⟶ M.X (c - 1) := hex.liftFromProjective _ hzg
  refine exists_homotopy_of_comp_d_eq (f ≫ g) c
    (fun i hi ↦ by rw [HomologicalComplex.comp_f, hf i hi, zero_comp]) l ?_
  simpa [z, l] using congr($(hex.liftFromProjective_comp _ hzg) ≫ M.iCycles c)

variable {R : Type*} [CommSemiring R] [Linear R C] {I : Ideal R}

/-- Let `K` be a complex of projectives which vanishes in degrees `> b`, whose homology is killed by
the ideal `I`. Then multiplication by an element of `I ^ n` on `K` is homotopic to a morphism which
vanishes in degrees `> b - n`. -/
theorem exists_homotopy_smul_id_of_mem_pow (hK : ∀ i, Projective (K.X i))
    (hI : ∀ x ∈ I, ∀ i, x • 𝟙 (K.homology i) = 0) (b : ℤ) [K.IsStrictlyLE b] (n : ℕ) {x : R}
    (hx : x ∈ I ^ n) :
    ∃ f : K ⟶ K, Nonempty (Homotopy (x • 𝟙 K) f) ∧ ∀ i, b - n < i → f.f i = 0 := by
  induction n generalizing x with
  | zero => exact ⟨x • 𝟙 K, ⟨.refl _⟩, fun i hi ↦
      (K.isZero_of_isStrictlyLE b i (by lia)).eq_of_src _ _⟩
  | succ n ih =>
    rw [pow_succ] at hx
    induction hx using Submodule.mul_induction_on' with
    | mem_mul_mem y hy z hz =>
      obtain ⟨f, ⟨h⟩, hf⟩ := ih hy
      obtain ⟨f', ⟨h'⟩, hf'⟩ := exists_homotopy_comp_of_homologyMap_eq_zero f (z • 𝟙 K) (b - n) hf
        (by rw [HomologicalComplex.homologyMap_smul, HomologicalComplex.homologyMap_id, hI z hz])
      refine ⟨f', ⟨(Homotopy.ofEq ?_).trans ((h.compRight (z • 𝟙 K)).trans h')⟩,
        fun i hi ↦ hf' i (by push_cast at hi; lia)⟩
      simp [smul_smul, mul_comm]
    | add y _ z _ hy hz =>
      obtain ⟨f, ⟨h⟩, hf⟩ := hy
      obtain ⟨g, ⟨h'⟩, hg⟩ := hz
      exact ⟨f + g, ⟨(Homotopy.ofEq (add_smul _ _ _)).trans (h.add h')⟩, fun i hi ↦ by
        rw [HomologicalComplex.add_f_apply, hf i hi, hg i hi, add_zero]⟩

/-- **Scalars killing homology are nilpotent up to homotopy.** Let `K` be a complex of projectives
concentrated in the degrees `[a, b]`, whose homology is killed by the ideal `I`. If `b < a + n`,
then multiplication by an element of `I ^ n` on `K` is null-homotopic. -/
theorem nonempty_homotopy_smul_id_zero_of_mem_pow (hK : ∀ i, Projective (K.X i))
    (hI : ∀ x ∈ I, ∀ i, x • 𝟙 (K.homology i) = 0) {a b : ℤ} [K.IsStrictlyGE a] [K.IsStrictlyLE b]
    {n : ℕ} (hn : b < a + n) {x : R} (hx : x ∈ I ^ n) :
    Nonempty (Homotopy (x • 𝟙 K) 0) := by
  obtain ⟨f, ⟨h⟩, hf⟩ := exists_homotopy_smul_id_of_mem_pow hK hI b n hx
  refine ⟨h.trans (.ofEq (HomologicalComplex.hom_ext _ _ fun i ↦ ?_))⟩
  obtain hi | hi := le_or_gt i (b - n)
  · exact (K.isZero_of_isStrictlyGE a i (by lia)).eq_of_src _ _
  · exact hf i hi

end Abelian

section ModuleCat

variable {A : Type u} [CommRing A] {K : CochainComplex (ModuleCat.{v} A) ℤ}

open TensorProduct in
/-- **Extension of scalars and torsion homology.** Let `K` be a complex of projective `A`-modules
concentrated in the degrees `[a, b]`, whose homology is killed by the ideal `I`, and let `B` be an
`A`-algebra, not necessarily flat. If `b < a + n`, then the elements of `I ^ n` carry the cycles of
`B ⊗[A] K` to boundaries. -/
theorem exists_baseChange_d_eq_smul {B : Type*} [Semiring B] [Algebra A B] {I : Ideal A}
    (hK : ∀ i, Module.Projective A (K.X i)) (hI : ∀ x ∈ I, ∀ i, x • 𝟙 (K.homology i) = 0)
    {a b : ℤ} [K.IsStrictlyGE a] [K.IsStrictlyLE b] {n : ℕ} (hn : b < a + n) {x : A}
    (hx : x ∈ I ^ n) {i : ℤ} (t : B ⊗[A] K.X i) (ht : (K.d i (i + 1)).hom.baseChange B t = 0) :
    ∃ w, (K.d (i - 1) i).hom.baseChange B w = x • t := by
  obtain ⟨h⟩ := nonempty_homotopy_smul_id_zero_of_mem_pow
    (fun i ↦ have := hK i; ModuleCat.projective_of_categoryTheory_projective _) hI hn hx
  have key := h.comm i
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) by simp),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i by simp)] at key
  have key' : x • LinearMap.id = (h.hom (i + 1) i).hom ∘ₗ (K.d i (i + 1)).hom +
      (K.d (i - 1) i).hom ∘ₗ (h.hom i (i - 1)).hom := by
    simpa using congrArg ModuleCat.Hom.hom key
  have ht' := LinearMap.congr_fun (congrArg (LinearMap.baseChange B) key') t
  refine ⟨(h.hom i (i - 1)).hom.baseChange B t, ?_⟩
  simpa [LinearMap.baseChange_smul, LinearMap.baseChange_add, LinearMap.baseChange_comp, ht]
    using ht'.symm

end ModuleCat

end CochainComplex
