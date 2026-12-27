/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Laurent.Newton.RegularSequence
public import TauCeti.Algebra.MvPolynomial.Laurent.TwistedDeRham
import TauCeti.RingTheory.KoszulComplex.Regular
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# The top cohomology of the Newton complex

Let `φ` be a Laurent polynomial in `n` variables over a field `k`, with Newton polytope
`Δ = Δ(φ)`, Newton filtration `F_a` and associated graded ring `gr`
(`TauCeti.LaurentRing.NewtonGraded`). The twisted Euler operators `D_i = θ_i + θ_i(φ)` raise the
Newton filtration by one, and their symbols are the multiplications by the *leading forms*
`G_i ∈ gr_1` of the Euler derivatives `θ_i φ` (`TauCeti.LaurentRing.newtonEulerForm`,
`TauCeti.LaurentRing.newtonSymbol_twistedEuler`). In particular the `D_i` preserve the cone
algebra `A = ⋃_a F_a`, the span of the monomials whose exponents lie in the cone over `Δ`
(`TauCeti.LaurentRing.newtonConeTwistedEuler`). The twisted de Rham complex of the torus with
coefficients in `A` is the *Newton complex*; it is the Koszul complex of the `D_i` on `A`, and its
top cohomology is `A / ∑ᵢ D_i(A)`.

This file proves that if `G_1, …, G_n` is a weakly regular sequence on `gr`, then
`A / ∑ᵢ D_i(A)` has dimension `n! · vol(Δ)`, the dimension of `gr / (G_1, …, G_n)`
(`TauCeti.LaurentRing.finrank_quotient_iSup_range_newtonConeTwistedEuler`). When `φ` is
convenient, `A` is the whole Laurent ring, so the top twisted de Rham cohomology
`H^n_dR(T, E^φ) = k[x^{±1}] / ∑ᵢ D_i(k[x^{±1}])` of the torus itself has dimension `n! · vol(Δ)`
(`TauCeti.LaurentRing.IsConvenient.finrank_quotient_iSup_range_twistedEuler`). By Kouchnirenko's
theorem the leading forms are regular when `Δ` is full dimensional and `φ` is Newton-nondegenerate;
that theorem is not proved here.

## Proof

The heart of the argument is **strictness**: if `y ∈ F_a` is of the form `∑ᵢ D_i x_i` with
`x_i ∈ A`, then it is of that form with `x_i ∈ F_{a-1}`. Suppose `x_i ∈ F_b` with `b > a - 1`.
The degree-`b + 1` symbol of `y` vanishes, so the symbols `s_i ∈ gr_b` of the `x_i` satisfy
`∑ᵢ G_i s_i = 0`. As the `G_i` are weakly regular, the first Koszul homology of `gr` vanishes
(`TauCeti.exists_eq_sum_sub_mul_of_sum_mul_eq_zero`): `s_j = ∑ᵢ (c_{ij} - c_{ji}) G_i` with
`c_{ij} ∈ gr_{b-1}`. Lifting the `c_{ij}` to `w_{ij} ∈ F_{b-1}` and replacing `x_j` by
`x_j - ∑ᵢ D_i (w_{ij} - w_{ji})` does not change `∑ᵢ D_i x_i`, because the `D_i` commute, and
lowers every `x_j` into `F_{<b}`. Since each `F_b` is finite dimensional, this descent terminates.

Now choose monomials `x^m`, `m ∈ B`, whose classes form a basis of `gr / (G_1, …, G_n)`, and let
`V` be their span in the Laurent ring. Every element of `F_b` is congruent modulo `V + ∑ᵢ D_i(A)`
to an element of `F_{<b}`, by lifting its symbol; and an element of `V ∩ ∑ᵢ D_i(A)` lying in `F_b`
has, by strictness, a symbol in `(G_1, …, G_n)`, which forces it into `F_{<b}`. By induction on the
Newton height, `V` is a complement of `∑ᵢ D_i(A)` in `A`, so `A / ∑ᵢ D_i(A) ≅ V` has the dimension
of `gr / (G_1, …, G_n)`, which is `n! · vol(Δ)`
(`TauCeti.LaurentRing.NewtonGraded.finrank_quotient_ofList_of_isWeaklyRegular`).

## References

* A. Adolphson and S. Sperber, *On twisted de Rham cohomology*, Nagoya Math. J. 146 (1997),
  §§2–4, for the comparison of the Newton complex with its associated graded complex.
* A. G. Kouchnirenko, *Polyèdres de Newton et nombres de Milnor*, Invent. Math. 32 (1976), §2.
-/

public section

open AddMonoidAlgebra MeasureTheory Module

namespace TauCeti.LaurentRing

variable {R K : Type*}

/-! ### The leading forms of the Euler derivatives -/

section CommRing

variable [CommRing R]

variable (φ : LaurentRing R K) in
/-- The **leading form** of the Euler derivative `θ_i φ = x_i ∂φ/∂x_i`: its symbol in the degree-one
part of the associated graded ring of the Newton filtration, which keeps the monomials of `θ_i φ`
of Newton height exactly one. These are the classes of the Euler derivatives of the face
polynomials of `φ` in Kouchnirenko's theorem. -/
noncomputable def newtonEulerForm (i : K) : NewtonGraded φ :=
  newtonSymbol φ 1 ⟨eulerDerivation i φ, eulerDerivation_self_mem_newtonFiltration_one φ i⟩

variable {φ : LaurentRing R K}

/-- The leading form of `θ_i φ` is homogeneous of degree one. -/
theorem newtonEulerForm_mem_newtonGradedPiece (i : K) :
    newtonEulerForm φ i ∈ newtonGradedPiece φ 1 :=
  (range_newtonSymbol 1).le ⟨_, rfl⟩

/-- The coordinates of the leading form of `θ_i φ`: the coefficient of `x^m` is `m_i` times the
coefficient of `x^m` in `φ` when `x^m` has Newton height one, and `0` otherwise. -/
@[simp]
theorem NewtonGraded.basis_repr_newtonEulerForm (i : K) (m : newtonConeMonoid φ) :
    (NewtonGraded.basis φ).repr (newtonEulerForm φ i) m =
      if gauge (newtonPolytope φ) (latticePoint (m : K →₀ ℤ)) = 1 then
        ((m : K →₀ ℤ) i : R) * φ.coeff m else 0 := by
  simp [newtonEulerForm, coeff_eulerDerivation]

/-- The symbol map does not depend on how the degree is written. -/
private theorem newtonSymbol_congr {a b : ℝ} (h : a = b) (f : LaurentRing R K)
    (ha : f ∈ newtonFiltration φ a) (hb : f ∈ newtonFiltration φ b) :
    newtonSymbol φ a ⟨f, ha⟩ = newtonSymbol φ b ⟨f, hb⟩ := by
  subst h
  rfl

/-- **The symbol of a twisted Euler operator**: for `f ∈ F_a`, the symbol of
`(θ_i + θ_i(φ)) f ∈ F_{a+1}` is the leading form of `θ_i φ` times the symbol of `f`. The term
`θ_i f` lies in `F_a`, so it does not contribute. -/
theorem newtonSymbol_twistedEuler (i : K) {a : ℝ} (f : newtonFiltration φ a) :
    newtonSymbol φ (a + 1) ⟨twistedEuler φ i f, twistedEuler_mem_newtonFiltration i f.property⟩ =
      newtonEulerForm φ i * newtonSymbol φ a f := by
  have hθ := eulerDerivation_self_mem_newtonFiltration_one φ i
  have h₁ : eulerDerivation i (f : LaurentRing R K) ∈ newtonFiltration φ (a + 1) :=
    newtonFiltration_mono φ (by linarith) (eulerDerivation_mem_newtonFiltration i f.property)
  have h₂ : eulerDerivation i φ * f ∈ newtonFiltration φ (a + 1) :=
    add_comm 1 a ▸ mul_mem_newtonFiltration hθ f.property
  have hsplit : (⟨twistedEuler φ i f, twistedEuler_mem_newtonFiltration i f.property⟩ :
      newtonFiltration φ (a + 1)) = ⟨_, h₁⟩ + ⟨_, h₂⟩ := Subtype.ext (twistedEuler_apply φ i f)
  have hker : newtonSymbol φ (a + 1) ⟨_, h₁⟩ = 0 := by
    rw [← LinearMap.mem_ker, ker_newtonSymbol, Submodule.mem_comap, Submodule.subtype_apply]
    exact IsFiltration.is_le (F := newtonFiltration φ) (by linarith : a < a + 1)
      (eulerDerivation_mem_newtonFiltration i f.property)
  rw [hsplit, map_add, hker, zero_add,
    newtonSymbol_congr (add_comm a 1) _ h₂ (mul_mem_newtonFiltration hθ f.property)]
  exact newtonSymbol_mul (φ := φ) ⟨_, hθ⟩ f

/-- An element of the cone algebra `⋃_a F_a` lies in some step of the Newton filtration. -/
private theorem exists_mem_newtonFiltration_of_mem_iSup {f : LaurentRing R K}
    (hf : f ∈ ⨆ a, newtonFiltration φ a) : ∃ a, f ∈ newtonFiltration φ a :=
  (Submodule.mem_iSup_of_directed _ (newtonFiltration_mono φ).directed_le).1 hf

/-- The twisted Euler operators preserve the cone algebra `⋃_a F_a`. -/
theorem twistedEuler_mem_iSup_newtonFiltration (i : K) {f : LaurentRing R K}
    (hf : f ∈ ⨆ a, newtonFiltration φ a) : twistedEuler φ i f ∈ ⨆ a, newtonFiltration φ a := by
  obtain ⟨a, ha⟩ := exists_mem_newtonFiltration_of_mem_iSup hf
  exact Submodule.mem_iSup_of_mem (a + 1) (twistedEuler_mem_newtonFiltration i ha)

variable (φ) in
/-- The twisted Euler operator `θ_i + θ_i(φ)` acting on the cone algebra `⋃_a F_a`, the span of
the monomials whose exponents lie in the cone over the Newton polytope. These operators define the
Newton complex, whose top cohomology is the quotient of the cone algebra by their ranges. -/
noncomputable def newtonConeTwistedEuler (i : K) : Module.End R ↥(⨆ a, newtonFiltration φ a) :=
  (twistedEuler φ i).restrict fun _ hf ↦ twistedEuler_mem_iSup_newtonFiltration i hf

@[simp]
theorem coe_newtonConeTwistedEuler_apply (i : K) (f : ↥(⨆ a, newtonFiltration φ a)) :
    (newtonConeTwistedEuler φ i f : LaurentRing R K) = twistedEuler φ i f :=
  (rfl)

/-- The sum of the ranges of the twisted Euler operators on the cone algebra, viewed in the Laurent
ring, is the sum of the images of the cone algebra under the twisted Euler operators. -/
private theorem map_subtype_iSup_range_newtonConeTwistedEuler :
    (⨆ i, LinearMap.range (newtonConeTwistedEuler φ i)).map
        (⨆ a, newtonFiltration φ a).subtype =
      ⨆ i, (⨆ a, newtonFiltration φ a).map (twistedEuler φ i) := by
  rw [Submodule.map_iSup]
  refine iSup_congr fun i ↦ ?_
  have h : (⨆ a, newtonFiltration φ a).subtype ∘ₗ newtonConeTwistedEuler φ i =
      twistedEuler φ i ∘ₗ (⨆ a, newtonFiltration φ a).subtype := LinearMap.ext fun _ ↦ rfl
  rw [← LinearMap.range_comp, h, LinearMap.range_comp, Submodule.range_subtype]

end CommRing

/-! ### Coefficients in the graded ring -/

section Field

variable {k : Type*} [Field k] {φ : LaurentRing k K}

namespace NewtonGraded

variable (φ) in
/-- The coefficient map from the Laurent ring to `gr`: `x^m` goes to the basis vector `x^m` if `m`
lies in the Newton cone, and to `0` otherwise. On `F_b` its degree-`b` component is the symbol. -/
private noncomputable def toGr : LaurentRing k K →ₗ[k] NewtonGraded φ :=
  (basis φ).repr.symm.toLinearMap ∘ₗ
    Finsupp.lcomapDomain (Subtype.val : newtonConeMonoid φ → K →₀ ℤ) Subtype.val_injective ∘ₗ
    (coeffLinearEquiv k).toLinearMap

variable (φ) in
/-- The lift from `gr` to the Laurent ring sending the basis vector `x^m` to the monomial `x^m`. -/
private noncomputable def ofGr : NewtonGraded φ →ₗ[k] LaurentRing k K :=
  (coeffLinearEquiv k).symm.toLinearMap ∘ₗ Finsupp.lmapDomain k k Subtype.val ∘ₗ
    (basis φ).repr.toLinearMap

private theorem basis_repr_toGr (f : LaurentRing k K) (m : newtonConeMonoid φ) :
    (basis φ).repr (toGr φ f) m = f.coeff m := by
  simp [toGr]

private theorem coeff_ofGr (x : NewtonGraded φ) (m : newtonConeMonoid φ) :
    (ofGr φ x).coeff m = (basis φ).repr x m := by
  simp [ofGr, Finsupp.mapDomain_apply_of_injective Subtype.val_injective]

private theorem coeff_ofGr_of_notMem (x : NewtonGraded φ) {m : K →₀ ℤ}
    (hm : m ∉ newtonConeMonoid φ) : (ofGr φ x).coeff m = 0 := by
  simp only [ofGr, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    coeffLinearEquiv_symm_apply, Finsupp.lmapDomain_apply]
  exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨m', rfl⟩; exact hm m'.property)

private theorem toGr_ofGr (x : NewtonGraded φ) : toGr φ (ofGr φ x) = x :=
  (basis φ).repr.injective <| Finsupp.ext fun m ↦ by rw [basis_repr_toGr, coeff_ofGr]

private theorem ofGr_injective : Function.Injective (ofGr φ) :=
  Function.LeftInverse.injective toGr_ofGr

/-- A homogeneous element of degree `b` of `gr` lifts into `F_b`. -/
private theorem ofGr_mem_newtonFiltration {x : NewtonGraded φ} {b : ℝ}
    (hx : x ∈ newtonGradedPiece φ b) : ofGr φ x ∈ newtonFiltration φ b := by
  refine mem_newtonFiltration_iff.2 fun m hm ↦ ?_
  by_cases hmc : m ∈ newtonConeMonoid φ
  · refine ⟨mem_newtonConeMonoid.1 hmc, (mem_newtonGradedPiece_iff.1 hx ⟨m, hmc⟩ ?_).le⟩
    rw [← coeff_ofGr]
    exact Finsupp.mem_support_iff.1 hm
  · exact absurd (coeff_ofGr_of_notMem x hmc) (Finsupp.mem_support_iff.1 hm)

private theorem proj_of_mem {x : NewtonGraded φ} {b : ℝ} (hx : x ∈ newtonGradedPiece φ b) :
    GradedAlgebra.proj (newtonGradedPiece φ) b x = x := by
  rw [GradedAlgebra.proj_apply]
  exact DirectSum.decompose_of_mem_same _ hx

private theorem proj_mem (b : ℝ) (x : NewtonGraded φ) :
    GradedAlgebra.proj (newtonGradedPiece φ) b x ∈ newtonGradedPiece φ b := by
  rw [GradedAlgebra.proj_apply]
  exact SetLike.coe_mem _

/-- The symbol of `f ∈ F_b` is the degree-`b` component of its coefficients. -/
private theorem newtonSymbol_eq_proj_toGr {b : ℝ} (f : newtonFiltration φ b) :
    newtonSymbol φ b f = GradedAlgebra.proj (newtonGradedPiece φ) b (toGr φ f) :=
  (basis φ).repr.injective <| Finsupp.ext fun m ↦ by
    rw [basis_repr_newtonSymbol, basis_repr_proj, basis_repr_toGr]

/-- An element of `F_b` lies in `F_{<b}` exactly when the degree-`b` component of its
coefficients vanishes. -/
private theorem mem_newtonFiltrationLT_iff_proj_toGr_eq_zero {b : ℝ} {f : LaurentRing k K}
    (hf : f ∈ newtonFiltration φ b) :
    f ∈ newtonFiltrationLT φ b ↔ GradedAlgebra.proj (newtonGradedPiece φ) b (toGr φ f) = 0 := by
  rw [← newtonSymbol_eq_proj_toGr ⟨f, hf⟩, ← LinearMap.mem_ker, ker_newtonSymbol]
  rfl

/-- The symbol of a twisted Euler operator, in terms of coefficients. -/
private theorem proj_toGr_twistedEuler (i : K) {a : ℝ} {f : LaurentRing k K}
    (hf : f ∈ newtonFiltration φ a) :
    GradedAlgebra.proj (newtonGradedPiece φ) (a + 1) (toGr φ (twistedEuler φ i f)) =
      newtonEulerForm φ i * GradedAlgebra.proj (newtonGradedPiece φ) a (toGr φ f) := by
  rw [← newtonSymbol_eq_proj_toGr ⟨_, twistedEuler_mem_newtonFiltration i hf⟩,
    ← newtonSymbol_eq_proj_toGr ⟨f, hf⟩]
  exact newtonSymbol_twistedEuler i ⟨f, hf⟩

/-- The symbol of a twisted Euler operator applied to a lift of a homogeneous element. -/
private theorem proj_toGr_twistedEuler_ofGr (i : K) {b : ℝ} {z : NewtonGraded φ}
    (hz : z ∈ newtonGradedPiece φ (b - 1)) :
    GradedAlgebra.proj (newtonGradedPiece φ) b (toGr φ (twistedEuler φ i (ofGr φ z))) =
      z * newtonEulerForm φ i := by
  have := proj_toGr_twistedEuler i (ofGr_mem_newtonFiltration hz)
  rw [sub_add_cancel] at this
  rw [this, toGr_ofGr, proj_of_mem hz, mul_comm]

/-- Multiplying by a leading form shifts homogeneous components by one. -/
private theorem proj_mul_newtonEulerForm (b : ℝ) (y : NewtonGraded φ) (i : K) :
    GradedAlgebra.proj (newtonGradedPiece φ) b (y * newtonEulerForm φ i) =
      GradedAlgebra.proj (newtonGradedPiece φ) (b - 1) y * newtonEulerForm φ i := by
  have := DirectSum.coe_decompose_mul_add_of_right_mem (newtonGradedPiece φ) (i := b - 1) (a := y)
    (newtonEulerForm_mem_newtonGradedPiece i)
  rw [sub_add_cancel] at this
  simpa only [GradedAlgebra.proj_apply] using this

/-- The degree-`b` component of an element of the ideal of the leading forms is a combination of
the leading forms with coefficients of degree `b - 1`. -/
private theorem exists_proj_eq_sum [Fintype K] {y : NewtonGraded φ}
    (hy : y ∈ Ideal.span (Set.range (newtonEulerForm φ))) (b : ℝ) :
    ∃ z : K → NewtonGraded φ, (∀ i, z i ∈ newtonGradedPiece φ (b - 1)) ∧
      GradedAlgebra.proj (newtonGradedPiece φ) b y = ∑ i, z i * newtonEulerForm φ i := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hy
  exact ⟨fun i ↦ GradedAlgebra.proj (newtonGradedPiece φ) (b - 1) (c i), fun i ↦ proj_mem _ _,
    by simp only [map_sum, proj_mul_newtonEulerForm]⟩

end NewtonGraded

open NewtonGraded

/-! ### Induction on the Newton height -/

/-- **Induction on the Newton height.** A property of submodules that holds for `0`, and holds for
`F_b` as soon as it holds for every `F_c` with `c < b`, holds for every `F_b`. This is well-founded
because the `F_b` are finite dimensional: `F_b` equals `F_{b₀}` for the largest height `b₀ ≤ b` of
a lattice point of the cone, and every `F_c` with `c < b₀` is strictly smaller. -/
private theorem newtonFiltration_induction [Finite K] {P : Submodule k (LaurentRing k K) → Prop}
    (hbot : P ⊥) (hstep : ∀ b, (∀ c < b, P (newtonFiltration φ c)) → P (newtonFiltration φ b))
    (b : ℝ) : P (newtonFiltration φ b) := by
  induction hN : finrank k (newtonFiltration φ b) using Nat.strong_induction_on generalizing b with
  | _ N ih =>
  set T := {m : K →₀ ℤ | latticePoint m ∈ ConvexCone.hull ℝ (newtonPolytope φ) ∧
    gauge (newtonPolytope φ) (latticePoint m) ≤ b}
  rcases T.eq_empty_or_nonempty with hT | hT
  · -- no monomial has height at most `b`
    suffices h : newtonFiltration φ b = ⊥ by rw [h]; exact hbot
    refine eq_bot_iff.2 fun f hf ↦ (Submodule.mem_bot k).2 ?_
    by_contra hne
    obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.2 (mt AddMonoidAlgebra.coeff_eq_zero.1 hne)
    exact (Set.eq_empty_iff_forall_notMem.1 hT) m (mem_newtonFiltration_iff.1 hf m hm)
  · obtain ⟨m₀, hm₀, hmax⟩ := Set.exists_max_image T
      (fun m ↦ gauge (newtonPolytope φ) (latticePoint m))
      (finite_setOf_mem_hull_newtonPolytope_and_gauge_le φ b) hT
    have heq : newtonFiltration φ (gauge (newtonPolytope φ) (latticePoint m₀)) =
        newtonFiltration φ b :=
      le_antisymm (newtonFiltration_mono φ hm₀.2) fun f hf ↦ mem_newtonFiltration_iff.2
        fun m hm ↦ ⟨(mem_newtonFiltration_iff.1 hf m hm).1,
          hmax m (mem_newtonFiltration_iff.1 hf m hm)⟩
    rw [← heq]
    refine hstep _ fun c hc ↦ ih _ ?_ c rfl
    -- `x^{m₀}` lies in `F_{h(m₀)}` but not in `F_c`
    rw [← hN, ← heq]
    refine Submodule.finrank_lt_finrank_of_lt (lt_iff_le_and_exists_mem_notMem.2
      ⟨newtonFiltration_mono φ hc.le, single m₀ 1, ?_, ?_⟩)
    · exact (single_mem_newtonFiltration_iff one_ne_zero).2 ⟨hm₀.1, le_rfl⟩
    · rw [single_mem_newtonFiltration_iff one_ne_zero]
      exact fun h ↦ (not_le.2 hc) h.2

/-- A finite family in `F_{<b}` lies in a common `F_c` with `c < b`. -/
private theorem exists_lt_forall_mem_newtonFiltration {ι : Type*} [Finite ι]
    {x : ι → LaurentRing k K} {b : ℝ} (hx : ∀ i, x i ∈ newtonFiltrationLT φ b) :
    ∃ c < b, ∀ i, x i ∈ newtonFiltration φ c := by
  have h₁ : ∀ i, ∃ c < b, x i ∈ newtonFiltration φ c := fun i ↦ by
    have hxi := mem_newtonFiltrationLT_iff.1 (hx i)
    rcases (x i).coeff.support.eq_empty_or_nonempty with he | hne
    · exact ⟨b - 1, by linarith, mem_newtonFiltration_iff.2 fun m hm ↦ by simp [he] at hm⟩
    · exact ⟨(x i).coeff.support.sup' hne fun m ↦ gauge (newtonPolytope φ) (latticePoint m),
        (Finset.sup'_lt_iff hne).2 fun m hm ↦ (hxi m hm).2, mem_newtonFiltration_iff.2
          fun m hm ↦ ⟨(hxi m hm).1,
            Finset.le_sup' (fun m ↦ gauge (newtonPolytope φ) (latticePoint m)) hm⟩⟩
  choose c hcb hc using h₁
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨b - 1, by linarith, fun i ↦ isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_max c
    exact ⟨c i₀, hcb i₀, fun i ↦ newtonFiltration_mono φ (hi₀ i) (hc i)⟩

/-- An element of `F_{<b}` lies in some `F_c` with `c < b`. -/
private theorem exists_lt_mem_newtonFiltration {f : LaurentRing k K} {b : ℝ}
    (hf : f ∈ newtonFiltrationLT φ b) : ∃ c < b, f ∈ newtonFiltration φ c := by
  obtain ⟨c, hcb, hc⟩ := exists_lt_forall_mem_newtonFiltration (ι := Unit) fun _ ↦ hf
  exact ⟨c, hcb, hc ()⟩

/-- A finite family in the cone algebra lies in a common step of the Newton filtration. -/
private theorem exists_forall_mem_newtonFiltration_of_mem_iSup {ι : Type*} [Finite ι]
    {x : ι → LaurentRing k K} (hx : ∀ i, x i ∈ ⨆ a, newtonFiltration φ a) :
    ∃ b, ∀ i, x i ∈ newtonFiltration φ b := by
  choose c hc using fun i ↦ exists_mem_newtonFiltration_of_mem_iSup (hx i)
  obtain ⟨b, -, hxb⟩ := exists_lt_forall_mem_newtonFiltration (φ := φ) (b := (⨆ i, c i) + 1)
    fun i ↦ IsFiltration.is_le (F := newtonFiltration φ)
      (by linarith [le_ciSup (Set.finite_range c).bddAbove i] : c i < (⨆ i, c i) + 1) (hc i)
  exact ⟨b, hxb⟩

/-! ### Strictness -/

variable [Fintype K]

/-- For a commuting family, `∑ⱼ D_j (∑ᵢ D_i (w_{ij} - w_{ji})) = 0`. -/
private theorem sum_twistedEuler_sum_twistedEuler_sub (w : K → K → LaurentRing k K) :
    ∑ j, twistedEuler φ j (∑ i, twistedEuler φ i (w i j - w j i)) = 0 := by
  simp only [map_sum, map_sub, Finset.sum_sub_distrib]
  rw [sub_eq_zero, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, (commute_twistedEuler φ i j).eq]

/-- **The graded step of strictness.** If `x_i ∈ F_b` and `∑ᵢ D_i x_i ∈ F_{<b+1}`, then the same
sum is `∑ᵢ D_i x'_i` with every `x'_i ∈ F_{<b}`: the symbols of the `x_i` form a Koszul cycle of
the leading forms, hence a Koszul boundary, which lifts. -/
private theorem exists_forall_mem_newtonFiltrationLT {n : ℕ} (e : Fin n ≃ K)
    (hreg : RingTheory.Sequence.IsWeaklyRegular (NewtonGraded φ)
      (List.ofFn fun j ↦ newtonEulerForm φ (e j)))
    {x : K → LaurentRing k K} {b : ℝ} (hx : ∀ i, x i ∈ newtonFiltration φ b)
    (hsum : ∑ i, twistedEuler φ i (x i) ∈ newtonFiltrationLT φ (b + 1)) :
    ∃ x' : K → LaurentRing k K, (∀ i, x' i ∈ newtonFiltrationLT φ b) ∧
      ∑ i, twistedEuler φ i (x' i) = ∑ i, twistedEuler φ i (x i) := by
  -- the symbols `s_i` of the `x_i` form a Koszul cycle
  have hs : ∑ i, GradedAlgebra.proj (newtonGradedPiece φ) b (toGr φ (x i)) *
      newtonEulerForm φ i = 0 := by
    have h0 := (mem_newtonFiltrationLT_iff_proj_toGr_eq_zero
      (sum_mem fun i _ ↦ twistedEuler_mem_newtonFiltration i (hx i))).1 hsum
    rw [map_sum, map_sum] at h0
    rw [← h0]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [proj_toGr_twistedEuler i (hx i), mul_comm]
  obtain ⟨c, hc⟩ := exists_eq_sum_sub_mul_of_sum_mul_eq_zero e hreg hs
  -- it is the boundary of the homogeneous elements `c'_{ij}` of degree `b - 1`
  obtain ⟨c', hc'def⟩ : ∃ c' : K → K → NewtonGraded φ,
      c' = fun i j ↦ GradedAlgebra.proj (newtonGradedPiece φ) (b - 1) (c i j) := ⟨_, rfl⟩
  have hc'mem : ∀ i j, c' i j - c' j i ∈ newtonGradedPiece φ (b - 1) := fun i j ↦ by
    rw [hc'def]
    exact sub_mem (proj_mem _ _) (proj_mem _ _)
  have hc' : ∀ j, GradedAlgebra.proj (newtonGradedPiece φ) b (toGr φ (x j)) =
      ∑ i, (c' i j - c' j i) * newtonEulerForm φ i := fun j ↦ by
    have := congrArg (GradedAlgebra.proj (newtonGradedPiece φ) b) (hc j)
    rw [proj_of_mem (proj_mem b _), map_sum] at this
    rw [this, hc'def]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [proj_mul_newtonEulerForm, map_sub]
  -- lift the boundary
  have hDw : ∀ i j, twistedEuler φ i (ofGr φ (c' i j - c' j i)) ∈ newtonFiltration φ b :=
    fun i j ↦ by
      simpa using twistedEuler_mem_newtonFiltration i (ofGr_mem_newtonFiltration (hc'mem i j))
  refine ⟨fun j ↦ x j - ∑ i, twistedEuler φ i (ofGr φ (c' i j - c' j i)), fun j ↦ ?_, ?_⟩
  · rw [mem_newtonFiltrationLT_iff_proj_toGr_eq_zero (sub_mem (hx j) (sum_mem fun i _ ↦ hDw i j)),
      map_sub, map_sub, map_sum, map_sum, hc' j, sub_eq_zero]
    exact Finset.sum_congr rfl fun i _ ↦ (proj_toGr_twistedEuler_ofGr i (hc'mem i j)).symm
  · simp only [map_sub, Finset.sum_sub_distrib]
    simpa [map_sub] using sum_twistedEuler_sum_twistedEuler_sub (φ := φ)
      fun i j ↦ ofGr φ (c' i j)

/-- **Strictness.** If `∑ᵢ D_i x_i ∈ F_a` with every `x_i ∈ F_b`, then the same sum is
`∑ᵢ D_i x'_i` with every `x'_i ∈ F_{a-1}`. -/
private theorem exists_forall_mem_newtonFiltration_sub_one {n : ℕ} (e : Fin n ≃ K)
    (hreg : RingTheory.Sequence.IsWeaklyRegular (NewtonGraded φ)
      (List.ofFn fun j ↦ newtonEulerForm φ (e j)))
    (a b : ℝ) {x : K → LaurentRing k K} (hx : ∀ i, x i ∈ newtonFiltration φ b)
    (hsum : ∑ i, twistedEuler φ i (x i) ∈ newtonFiltration φ a) :
    ∃ x' : K → LaurentRing k K, (∀ i, x' i ∈ newtonFiltration φ (a - 1)) ∧
      ∑ i, twistedEuler φ i (x' i) = ∑ i, twistedEuler φ i (x i) := by
  refine newtonFiltration_induction (P := fun W ↦ ∀ x : K → LaurentRing k K, (∀ i, x i ∈ W) →
    ∑ i, twistedEuler φ i (x i) ∈ newtonFiltration φ a → ∃ x' : K → LaurentRing k K,
      (∀ i, x' i ∈ newtonFiltration φ (a - 1)) ∧
        ∑ i, twistedEuler φ i (x' i) = ∑ i, twistedEuler φ i (x i)) ?_ ?_ b x hx hsum
  · intro x hx _
    refine ⟨x, fun i ↦ ?_, rfl⟩
    rw [(Submodule.mem_bot k).1 (hx i)]
    exact zero_mem _
  · intro b ih x hx hsum
    by_cases hb : b ≤ a - 1
    · exact ⟨x, fun i ↦ newtonFiltration_mono φ hb (hx i), rfl⟩
    obtain ⟨x', hx', hsum'⟩ := exists_forall_mem_newtonFiltrationLT e hreg hx
      (IsFiltration.is_le (F := newtonFiltration φ) (by linarith : a < b + 1) hsum)
    obtain ⟨c, hcb, hc⟩ := exists_lt_forall_mem_newtonFiltration hx'
    obtain ⟨x'', hx'', hsum''⟩ := ih c hcb x' hc (hsum' ▸ hsum)
    exact ⟨x'', hx'', hsum''.trans hsum'⟩

/-! ### A complement of the coboundaries -/

/-- An element of `∑ᵢ D_i(A)` is a sum `∑ᵢ D_i x_i` with `x_i ∈ A`. -/
private theorem exists_eq_sum_of_mem_iSup_map {v : LaurentRing k K}
    (hv : v ∈ ⨆ i, (⨆ a, newtonFiltration φ a).map (twistedEuler φ i)) :
    ∃ x : K → LaurentRing k K, (∀ i, x i ∈ ⨆ a, newtonFiltration φ a) ∧
      ∑ i, twistedEuler φ i (x i) = v := by
  classical
  refine Submodule.iSup_induction _ (motive := fun v ↦ ∃ x : K → LaurentRing k K,
    (∀ i, x i ∈ ⨆ a, newtonFiltration φ a) ∧ ∑ i, twistedEuler φ i (x i) = v) hv (fun i v hv ↦ ?_)
    ⟨0, fun _ ↦ zero_mem _, by simp⟩ fun v₁ v₂ h₁ h₂ ↦ ?_
  · obtain ⟨y, hy, rfl⟩ := hv
    refine ⟨Pi.single i y, fun j ↦ ?_, ?_⟩
    · rcases eq_or_ne j i with rfl | hji
      · simpa using hy
      · simp [hji]
    · rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji]) (by simp), Pi.single_eq_same]
  · obtain ⟨x₁, hx₁, rfl⟩ := h₁
    obtain ⟨x₂, hx₂, rfl⟩ := h₂
    exact ⟨x₁ + x₂, fun i ↦ add_mem (hx₁ i) (hx₂ i), by
      simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]⟩

omit [Fintype K] in
/-- There is a space `W` of monomials of `gr` mapping isomorphically onto
`gr / (G_1, …, G_n)`; being spanned by monomials, it is stable under taking homogeneous
components. -/
private theorem exists_monomial_complement :
    ∃ W : Submodule k (NewtonGraded φ),
      (∀ b, ∀ w ∈ W, GradedAlgebra.proj (newtonGradedPiece φ) b w ∈ W) ∧
      (∀ y, ∃ w ∈ W, y - w ∈ Ideal.span (Set.range (newtonEulerForm φ))) ∧
      (∀ w ∈ W, w ∈ Ideal.span (Set.range (newtonEulerForm φ)) → w = 0) := by
  set I := Ideal.span (Set.range (newtonEulerForm φ))
  set q := (Ideal.Quotient.mkₐ k I).toLinearMap
  obtain ⟨κ, f, -, hspan, hli⟩ := exists_linearIndependent' k (q ∘ basis φ)
  have htop : Submodule.span k (Set.range (q ∘ basis φ)) = ⊤ := by
    rw [Set.range_comp, ← Submodule.map_span, (basis φ).span_eq, Submodule.map_top,
      LinearMap.range_eq_top]
    exact Ideal.Quotient.mkₐ_surjective k I
  refine ⟨Submodule.span k (Set.range (basis φ ∘ f)), fun b ↦ ?_, fun y ↦ ?_, fun w hw hwI ↦ ?_⟩
  · -- the projection of a basis vector is itself or zero
    suffices h : Submodule.span k (Set.range (basis φ ∘ f)) ≤
        (Submodule.span k (Set.range (basis φ ∘ f))).comap
          (GradedAlgebra.proj (newtonGradedPiece φ) b) from fun w hw ↦ h hw
    refine Submodule.span_le.2 ?_
    rintro _ ⟨t, rfl⟩
    rw [Function.comp_apply]
    have hm := basis_mem_newtonGradedPiece (f t)
    by_cases hb : gauge (newtonPolytope φ) (latticePoint (f t : K →₀ ℤ)) = b
    · rw [SetLike.mem_coe, Submodule.mem_comap, proj_of_mem (hb ▸ hm)]
      exact Submodule.subset_span ⟨t, rfl⟩
    · rw [SetLike.mem_coe, Submodule.mem_comap, GradedAlgebra.proj_apply,
        DirectSum.decompose_of_mem_ne _ hm hb]
      exact zero_mem _
  · have hy : q y ∈ (Submodule.span k (Set.range (basis φ ∘ f))).map q := by
      rw [Submodule.map_span, ← Set.range_comp, ← Function.comp_assoc, hspan, htop]
      exact Submodule.mem_top
    obtain ⟨w, hw, hwy⟩ := hy
    refine ⟨w, hw, Ideal.Quotient.eq.1 ?_⟩
    simpa [q] using hwy.symm
  · exact (Submodule.disjoint_def.1 (Submodule.range_ker_disjoint hli)) w hw
      (Ideal.Quotient.eq_zero_iff_mem.2 hwI)

omit [Fintype K] in
/-- Lifting a space of monomials complementary to the ideal of the leading forms, every element
of the cone algebra is congruent to a lift modulo `∑ᵢ D_i(A)`. -/
private theorem newtonFiltration_le_sup [Finite K] {W : Submodule k (NewtonGraded φ)}
    (hWproj : ∀ b, ∀ w ∈ W, GradedAlgebra.proj (newtonGradedPiece φ) b w ∈ W)
    (hWspan : ∀ y, ∃ w ∈ W, y - w ∈ Ideal.span (Set.range (newtonEulerForm φ))) (b : ℝ) :
    newtonFiltration φ b ≤
      W.map (ofGr φ) ⊔ ⨆ i, (⨆ a, newtonFiltration φ a).map (twistedEuler φ i) := by
  have := Fintype.ofFinite K
  refine newtonFiltration_induction (P := (· ≤ _)) bot_le (fun b ih f hf ↦ ?_) b
  set pr := GradedAlgebra.proj (newtonGradedPiece φ)
  obtain ⟨w, hw, hwI⟩ := hWspan (pr b (toGr φ f))
  obtain ⟨z, hz, hzsum⟩ := exists_proj_eq_sum hwI b
  rw [map_sub, proj_of_mem (proj_mem _ _)] at hzsum
  -- subtract the lift of the symbol of `f`, which is a lift of a monomial plus a coboundary
  set f' := f - ofGr φ (pr b w) - ∑ i, twistedEuler φ i (ofGr φ (z i))
  have hf' : f' ∈ newtonFiltration φ b := by
    refine sub_mem (sub_mem hf (ofGr_mem_newtonFiltration (proj_mem _ _)))
      (sum_mem fun i _ ↦ ?_)
    simpa using twistedEuler_mem_newtonFiltration i (ofGr_mem_newtonFiltration (hz i))
  have hf'lt : f' ∈ newtonFiltrationLT φ b := by
    rw [mem_newtonFiltrationLT_iff_proj_toGr_eq_zero hf', map_sub, map_sub, map_sub, map_sub,
      map_sum, map_sum, toGr_ofGr, proj_of_mem (proj_mem _ _)]
    simp only [proj_toGr_twistedEuler_ofGr _ (hz _), ← hzsum, sub_self]
  obtain ⟨c, hcb, hc⟩ := exists_lt_mem_newtonFiltration hf'lt
  have hfeq : f = f' + ofGr φ (pr b w) + ∑ i, twistedEuler φ i (ofGr φ (z i)) := by
    simp only [f']
    abel
  rw [hfeq]
  refine add_mem (add_mem (ih c hcb hc) (Submodule.mem_sup_left ⟨_, hWproj b w hw, rfl⟩))
    (Submodule.mem_sup_right (sum_mem fun i _ ↦ Submodule.mem_iSup_of_mem i ⟨_, ?_, rfl⟩))
  exact Submodule.mem_iSup_of_mem (b - 1) (ofGr_mem_newtonFiltration (hz i))

variable {n : ℕ} (e : Fin n ≃ K)

omit [Fintype K] in
/-- The ideal generated by the leading forms, given as a list, is the span of their range. -/
private theorem ofList_newtonEulerForm :
    Ideal.ofList (List.ofFn fun j ↦ newtonEulerForm φ (e j)) =
      Ideal.span (Set.range (newtonEulerForm φ)) := by
  rw [Ideal.ofList_ofFn]
  exact congrArg Ideal.span (e.surjective.range_comp (newtonEulerForm φ))

variable (hreg : RingTheory.Sequence.IsWeaklyRegular (NewtonGraded φ)
    (List.ofFn fun j ↦ newtonEulerForm φ (e j)))
include hreg

omit [Fintype K] in
/-- A lift of a space of monomials complementary to the ideal of the leading forms meets
`∑ᵢ D_i(A)` only in `0`: by strictness, the symbol of an element of the intersection lies in the
ideal. -/
private theorem eq_zero_of_mem_map_of_mem_iSup [Finite K] {W : Submodule k (NewtonGraded φ)}
    (hWproj : ∀ b, ∀ w ∈ W, GradedAlgebra.proj (newtonGradedPiece φ) b w ∈ W)
    (hWdisj : ∀ w ∈ W, w ∈ Ideal.span (Set.range (newtonEulerForm φ)) → w = 0) (b : ℝ) :
    ∀ v ∈ newtonFiltration φ b, v ∈ W.map (ofGr φ) →
      v ∈ ⨆ i, (⨆ a, newtonFiltration φ a).map (twistedEuler φ i) → v = 0 := by
  have := Fintype.ofFinite K
  refine newtonFiltration_induction (P := fun U ↦ ∀ v ∈ U, v ∈ W.map (ofGr φ) →
      v ∈ ⨆ i, (⨆ a, newtonFiltration φ a).map (twistedEuler φ i) → v = 0)
    (fun v hv _ _ ↦ (Submodule.mem_bot k).1 hv) (fun b ih v hv hvW hvS ↦ ?_) b
  obtain ⟨w, hw, rfl⟩ := hvW
  obtain ⟨x, hxA, hxsum⟩ := exists_eq_sum_of_mem_iSup_map hvS
  obtain ⟨B, hB⟩ := exists_forall_mem_newtonFiltration_of_mem_iSup hxA
  obtain ⟨x', hx', hsum'⟩ :=
    exists_forall_mem_newtonFiltration_sub_one e hreg b B hB (hxsum ▸ hv)
  -- the symbol of `v` lies in the ideal of the leading forms, and in `W`
  have hI : GradedAlgebra.proj (newtonGradedPiece φ) b (toGr φ (ofGr φ w)) ∈
      Ideal.span (Set.range (newtonEulerForm φ)) := by
    rw [← hxsum, ← hsum', map_sum, map_sum]
    refine sum_mem fun i _ ↦ ?_
    have := proj_toGr_twistedEuler i (hx' i)
    rw [sub_add_cancel] at this
    rw [this]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  rw [toGr_ofGr] at hI
  have hlt : ofGr φ w ∈ newtonFiltrationLT φ b := by
    rw [mem_newtonFiltrationLT_iff_proj_toGr_eq_zero hv, toGr_ofGr]
    exact hWdisj _ (hWproj b w hw) hI
  obtain ⟨c, hcb, hc⟩ := exists_lt_mem_newtonFiltration hlt
  exact ih c hcb _ hc ⟨w, hw, rfl⟩ hvS

omit [Fintype K] in
/-- The quotient of the cone algebra by the ranges of the twisted Euler operators is isomorphic to
the quotient of `gr` by the leading forms. -/
private theorem nonempty_linearEquiv_quotient [Finite K] :
    Nonempty ((↥(⨆ a, newtonFiltration φ a) ⧸ ⨆ i, LinearMap.range (newtonConeTwistedEuler φ i))
      ≃ₗ[k] NewtonGraded φ ⧸ Ideal.span (Set.range (newtonEulerForm φ))) := by
  have := Fintype.ofFinite K
  set A := ⨆ a, newtonFiltration φ a
  set I := Ideal.span (Set.range (newtonEulerForm φ))
  obtain ⟨W, hWproj, hWspan, hWdisj⟩ := exists_monomial_complement (φ := φ)
  set V := W.map (ofGr φ)
  have hS := map_subtype_iSup_range_newtonConeTwistedEuler (φ := φ)
  -- `W ≃ gr / I`
  let eW : W ≃ₗ[k] NewtonGraded φ ⧸ I :=
    LinearEquiv.ofBijective ((Ideal.Quotient.mkₐ k I).toLinearMap ∘ₗ W.subtype)
      ⟨(injective_iff_map_eq_zero _).2 fun w hw ↦ Subtype.ext
        (hWdisj w w.property (Ideal.Quotient.eq_zero_iff_mem.1 hw)), fun y ↦ by
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
        obtain ⟨w, hw, hyw⟩ := hWspan y
        exact ⟨⟨w, hw⟩, (Ideal.Quotient.eq.2 hyw).symm⟩⟩
  have hVA : V ≤ A := by
    rintro _ ⟨w, -, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, ofGr φ w ∈ newtonFiltration φ b := by
      refine ⟨(ofGr φ w).coeff.support.sum fun m ↦ gauge (newtonPolytope φ) (latticePoint m),
        mem_newtonFiltration_iff.2 fun m hm ↦ ⟨?_, Finset.single_le_sum
          (f := fun m ↦ gauge (newtonPolytope φ) (latticePoint m))
          (fun _ _ ↦ gauge_nonneg _) hm⟩⟩
      by_contra hmc
      exact Finsupp.mem_support_iff.1 hm (coeff_ofGr_of_notMem w fun h ↦ hmc
        (mem_newtonConeMonoid.1 h))
    exact Submodule.mem_iSup_of_mem b hb
  -- `V` is a complement of `∑ᵢ D_i(A)` in `A`
  have hcompl :
      IsCompl (⨆ i, LinearMap.range (newtonConeTwistedEuler φ i)) (V.comap A.subtype) := by
    refine ⟨Submodule.disjoint_def.2 fun x hxS hxV ↦ ?_, codisjoint_iff.2 (eq_top_iff.2
      fun x _ ↦ ?_)⟩
    · obtain ⟨b, hb⟩ := exists_mem_newtonFiltration_of_mem_iSup x.property
      exact Subtype.ext (eq_zero_of_mem_map_of_mem_iSup e hreg hWproj hWdisj b _ hb hxV
        (hS ▸ Submodule.mem_map_of_mem hxS))
    · obtain ⟨b, hb⟩ := exists_mem_newtonFiltration_of_mem_iSup x.property
      obtain ⟨v, hv, s, hs, hvs⟩ := Submodule.mem_sup.1 (newtonFiltration_le_sup hWproj hWspan b hb)
      rw [← hS] at hs
      obtain ⟨t, ht, rfl⟩ := hs
      refine Submodule.mem_sup.2 ⟨t, ht, ⟨v, hVA hv⟩, hv, Subtype.ext ?_⟩
      simp [← hvs, add_comm]
  exact ⟨(Submodule.quotientEquivOfIsCompl _ _ hcompl).trans
    ((Submodule.comapSubtypeEquivOfLe hVA).trans
      ((Submodule.equivMapOfInjective (ofGr φ) ofGr_injective W).symm.trans eW))⟩

/-- The leading forms, enumerated by `e`, form a list of length `n` of homogeneous elements of
degree one, and `n` is the number of variables. -/
private theorem finrank_quotient_newtonEulerForm :
    (finrank k (NewtonGraded φ ⧸ Ideal.span (Set.range (newtonEulerForm φ))) : ℝ) =
      (Fintype.card K).factorial * volume.real (newtonPolytope φ) := by
  rw [← ofList_newtonEulerForm e]
  refine NewtonGraded.finrank_quotient_ofList_of_isWeaklyRegular (fun r hr ↦ ?_) hreg ?_
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hr
    exact newtonEulerForm_mem_newtonGradedPiece _
  · rw [List.length_ofFn, ← Fintype.card_fin n]
    exact Fintype.card_congr e

/-! ### The dimension of the top cohomology -/

/-- **The top cohomology of the Newton complex** (Adolphson–Sperber, Kouchnirenko). Let `φ` be a
Laurent polynomial in `n` variables over a field, and suppose that the leading forms
`G_1, …, G_n` of the Euler derivatives `θ_i φ`, enumerated by `e`, form a weakly regular sequence
on the associated graded ring of the Newton filtration. Then the quotient of the cone algebra
`⋃_a F_a` by the ranges of the twisted Euler operators `θ_i + θ_i(φ)` has dimension
`n! · vol(Δ(φ))`, the volume being normalized so that `ℤ^n` has covolume one. -/
theorem finrank_quotient_iSup_range_newtonConeTwistedEuler :
    (finrank k (↥(⨆ a, newtonFiltration φ a) ⧸
        ⨆ i, LinearMap.range (newtonConeTwistedEuler φ i)) : ℝ) =
      (Fintype.card K).factorial * volume.real (newtonPolytope φ) := by
  obtain ⟨eq⟩ := nonempty_linearEquiv_quotient e hreg
  rw [eq.finrank_eq, finrank_quotient_newtonEulerForm e hreg]

omit [Fintype K] in
/-- Under the hypotheses of
`TauCeti.LaurentRing.finrank_quotient_iSup_range_newtonConeTwistedEuler`, the top cohomology of
the Newton complex is finite dimensional. -/
theorem finiteDimensional_quotient_iSup_range_newtonConeTwistedEuler [Finite K] :
    FiniteDimensional k (↥(⨆ a, newtonFiltration φ a) ⧸
      ⨆ i, LinearMap.range (newtonConeTwistedEuler φ i)) := by
  have := Fintype.ofFinite K
  obtain ⟨eq⟩ := nonempty_linearEquiv_quotient e hreg
  have := NewtonGraded.finiteDimensional_quotient_ofList_of_isWeaklyRegular hreg (by
    rw [List.length_ofFn, ← Fintype.card_fin n]
    exact Fintype.card_congr e)
  rw [ofList_newtonEulerForm e] at this
  exact eq.symm.finiteDimensional

omit [Fintype K] hreg in
/-- For a convenient `φ`, the twisted Euler operators on the cone algebra have the same cokernel as
on the whole Laurent ring. -/
private theorem IsConvenient.nonempty_linearEquiv_quotient (hφ : IsConvenient φ) :
    Nonempty ((↥(⨆ a, newtonFiltration φ a) ⧸ ⨆ i, LinearMap.range (newtonConeTwistedEuler φ i))
      ≃ₗ[k] LaurentRing k K ⧸ ⨆ i, LinearMap.range (twistedEuler φ i)) := by
  have hA : ⨆ a, newtonFiltration φ a = ⊤ := by
    rw [iSup_newtonFiltration, hφ.hull_newtonPolytope_eq_top]
    simp only [ConvexCone.mem_top, Set.ofPred_true, supported, Finsupp.supported_univ,
      Submodule.comap_top]
  refine ⟨Submodule.Quotient.equiv _ _ (LinearEquiv.ofTop _ hA) ?_⟩
  have h : ((LinearEquiv.ofTop _ hA : ↥(⨆ a, newtonFiltration φ a) ≃ₗ[k] LaurentRing k K) :
      ↥(⨆ a, newtonFiltration φ a) →ₗ[k] LaurentRing k K) = (⨆ a, newtonFiltration φ a).subtype :=
    LinearMap.ext fun _ ↦ rfl
  rw [h, map_subtype_iSup_range_newtonConeTwistedEuler, hA]
  simp only [Submodule.map_top]

/-- **The top twisted de Rham cohomology of the torus for a convenient Laurent polynomial.** If
`φ` is convenient and the leading forms of the Euler derivatives `θ_i φ`, enumerated by `e`, form a
weakly regular sequence on the associated graded ring of the Newton filtration, then
`H^n_dR(T, E^φ) = k[x^{±1}] / ∑ᵢ (θ_i + θ_i(φ)) k[x^{±1}]` has dimension `n! · vol(Δ(φ))`. -/
theorem IsConvenient.finrank_quotient_iSup_range_twistedEuler (hφ : IsConvenient φ) :
    (finrank k (LaurentRing k K ⧸ ⨆ i, LinearMap.range (twistedEuler φ i)) : ℝ) =
      (Fintype.card K).factorial * volume.real (newtonPolytope φ) := by
  obtain ⟨eq⟩ := hφ.nonempty_linearEquiv_quotient
  rw [← eq.finrank_eq, finrank_quotient_iSup_range_newtonConeTwistedEuler e hreg]

omit [Fintype K] in
/-- Under the hypotheses of
`TauCeti.LaurentRing.IsConvenient.finrank_quotient_iSup_range_twistedEuler`, the top twisted
de Rham cohomology of the torus is finite dimensional. -/
theorem IsConvenient.finiteDimensional_quotient_iSup_range_twistedEuler [Finite K]
    (hφ : IsConvenient φ) :
    FiniteDimensional k (LaurentRing k K ⧸ ⨆ i, LinearMap.range (twistedEuler φ i)) := by
  have := Fintype.ofFinite K
  obtain ⟨eq⟩ := hφ.nonempty_linearEquiv_quotient
  have := finiteDimensional_quotient_iSup_range_newtonConeTwistedEuler e hreg
  exact eq.finiteDimensional

end Field

end TauCeti.LaurentRing
