/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.VectorExtension
public import TauCeti.Algebra.AlgebraicGroup.VectorExtension.Section
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Averaging

/-!
# Splittings of vector extensions and their conjugacy

Let `1 → V → G → Q → 1` be an extension of affine groups over a commutative ring `R` whose
kernel is the vector group `V = Spec (Sym P)` of a finite projective module `P`. On coordinate
Hopf algebras it is given by `p : O(Q) → O(G)` and `i : O(G) → Sym P`
(`TauCeti.CommHopfAlgCat.IsShortExact`), and the points of `V` over a commutative `R`-algebra `A`
are written in the tensor coordinates `A ⊗[R] P*` (`TauCeti.AdditiveGroup.tensorPointsMulEquiv`).
Suppose that `Q` acts linearly on `V` through a comodule structure on `P*` over `O(Q)`, in the
sense that conjugation by a point `e` of `G` acts on `V` as the image of `e` in `Q` acts on `P*`.
This file relates the sections of `G → Q` to the algebraic cohomology of `Q` with coefficients in
`P*`, the Hochschild complex `TauCeti.Comodule.hochschildDifferential`.

* Any two regular sections `s` and `t` of `G → Q`, that is, sections of the underlying affine
  schemes, differ by a regular one-cochain `a`: `t(g) = a(g) s(g)` on every point `g` of `Q`.
  Conversely every regular one-cochain translates `s` into a regular section.
* The factor set of the translate of `s` by `a` is the factor set of `s` plus the coboundary of
  `a`. So the factor sets of the regular sections form exactly one cohomology class.
* The extension splits as group schemes exactly when the regular factor set of one, and hence
  every, regular section is a coboundary. A primitive `b` of the factor set corrects the section
  to the group-scheme section `TauCeti.CommHopfAlgCat.IsShortExact.correctedVectorSection`.
* Two group-scheme sections `σ` and `τ` differ by a regular one-cocycle. When it is the
  coboundary `g ↦ g • v - v` of some `v ∈ P*`, then `τ(g) = i(-v) σ(g) i(v)` for every point `g`
  of `Q`. So when every regular one-cocycle is a coboundary, any two group-scheme sections are
  conjugate by a single rational point of the kernel, independent of the value algebra.

Over a field `k`, when `Q` is linearly reductive, averaging against Sweedler's invariant
integral annihilates the positive-degree cohomology
(`hochschildDifferential_signedContractLast_sweedlerIntegral_of_cocycle` in the namespace
`TauCeti.Coalgebra.IsLinearlyReductive`). The regular sections of
`TauCeti.CommHopfAlgCat.IsShortExact.regularVectorSection` always exist, so such an extension
splits as group schemes, and any two of its splittings are conjugate by a rational point of the
kernel. In characteristic zero a reductive group is linearly reductive
(`TauCeti.reductiveCommHopfAlgProperty.linearlyReductive`), which is how these statements enter
the construction and conjugacy of Levi complements of a general affine group.

## Main declarations

* `TauCeti.CommHopfAlgCat.IsShortExact.exists_mapDomain_mul_eq_of_comp_eq_id`: two regular
  sections differ by a regular one-cochain.
* `TauCeti.CommHopfAlgCat.IsShortExact.exists_comp_eq_id_and_mapDomain_mul_eq`: every regular
  one-cochain translates a regular section into a regular section.
* `vectorFactorSet_eq_add_hochschildDifferential_of_mapDomain_mul_eq` in the same namespace: the
  factor set of the translate of a regular section by `a` changes by the coboundary of `a`.
* `TauCeti.CommHopfAlgCat.IsShortExact.exists_vectorFactorSet_eq_iff`: the factor sets of the
  regular sections form one cohomology class.
* `TauCeti.CommHopfAlgCat.IsShortExact.vectorFactorSet_toAlgHom_eq_zero`: the factor set of a
  group-scheme section vanishes.
* `TauCeti.CommHopfAlgCat.IsShortExact.exists_comp_eq_id_iff_exists_d_eq_vectorFactorSet`: the
  extension splits exactly when the factor set of a regular section is a coboundary.
* `TauCeti.CommHopfAlgCat.IsShortExact.exists_d_eq_zero_of_comp_eq_id`: two group-scheme sections
  differ by a regular one-cocycle.
* `TauCeti.CommHopfAlgCat.IsShortExact.mapDomain_eq_conj_of_mapDomain_mul_eq`: sections that
  differ by the coboundary of `v` are conjugate by `i(-v)`.
* `TauCeti.CommHopfAlgCat.IsShortExact.exists_mapDomain_eq_conj_of_comp_eq_id`: when regular
  one-cocycles are coboundaries, two group-scheme sections are conjugate by a rational point of
  the kernel.
* `TauCeti.CommHopfAlgCat.IsShortExact.exists_comp_eq_id_of_linearlyReductive` and
  `TauCeti.CommHopfAlgCat.IsShortExact.exists_mapDomain_eq_conj_of_linearlyReductive`: a vector
  extension of a linearly reductive group splits, and its splittings are conjugate.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§15.9–15.10.
* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., Part I, §§4.14–4.16.
* G. McNinch, *Levi decompositions of a linear algebraic group*, Transform. Groups 15 (2010),
  §§2.2–2.3 and §3.1.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.CommHopfAlgCat.IsShortExact

universe u

section Ring

variable {R : Type u} [CommRing R] {D E : _root_.CommHopfAlgCat.{u} R}
  {P : Type u} [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
  {p : D ⟶ E} {i : E ⟶ _root_.CommHopfAlgCat.of R (SymmetricAlgebra R P)}
  (h : IsShortExact p i)

include h in
/-- Two regular sections `s` and `t` of a vector extension differ by a regular one-cochain `a`
with values in the kernel: `t(g) = a(g) s(g)` on the points `g` of the quotient over every
commutative algebra. -/
theorem exists_mapDomain_mul_eq_of_comp_eq_id {s t : E →ₐ[R] D}
    (hs : s.comp p.hom.toAlgHom = AlgHom.id R D) (ht : t.comp p.hom.toAlgHom = AlgHom.id R D) :
    ∃ a : Module.Dual R P ⊗[R] D, ∀ (A : CommAlgCat.{u} R) (g : WithConv (D →ₐ[R] A)),
      BialgHom.mapDomain i.hom (AdditiveGroup.tensorPointsMulEquiv P A
          (Multiplicative.ofAdd (Comodule.pointCochain (Module.Dual R P) g.ofConv a))) *
        toConv (g.ofConv.comp s) = toConv (g.ofConv.comp t) := by
  -- The difference at the universal point `id : D → D` lies in the kernel; its tensor
  -- coordinates are the cochain, and naturality in the value algebra gives every other point.
  let S := h.vectorPointsExtension s hs (CommAlgCat.of R D)
  have hmem : toConv t * (toConv s)⁻¹ ∈ S.inl.range := by
    rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv]
    simp [S, hs, ht]
  obtain ⟨x, hx⟩ := hmem
  refine ⟨TensorProduct.comm R D (Module.Dual R P) x.toAdd, fun A g ↦ ?_⟩
  have hg := congrArg (AlgHom.mapValue g.ofConv) hx
  rw [← ofAdd_toAdd x, vectorPointsExtension_inl, ← BialgHom.mapDomain_mapValue_apply,
    AdditiveGroup.mapValue_tensorPointsMulEquiv] at hg
  rw [Comodule.pointCochain_comm, hg, map_mul, map_inv]
  simp

include h in
/-- Every regular one-cochain `a` with values in the kernel translates a regular section `s` of a
vector extension into a regular section `t`, with `t(g) = a(g) s(g)` on the points `g` of the
quotient over every commutative algebra. With `exists_mapDomain_mul_eq_of_comp_eq_id`, the
regular sections are exactly the translates of one of them by the regular one-cochains. -/
theorem exists_comp_eq_id_and_mapDomain_mul_eq {s : E →ₐ[R] D}
    (hs : s.comp p.hom.toAlgHom = AlgHom.id R D) (a : Module.Dual R P ⊗[R] D) :
    ∃ t : E →ₐ[R] D, t.comp p.hom.toAlgHom = AlgHom.id R D ∧
      ∀ (A : CommAlgCat.{u} R) (g : WithConv (D →ₐ[R] A)),
        BialgHom.mapDomain i.hom (AdditiveGroup.tensorPointsMulEquiv P A
            (Multiplicative.ofAdd (Comodule.pointCochain (Module.Dual R P) g.ofConv a))) *
          toConv (g.ofConv.comp s) = toConv (g.ofConv.comp t) := by
  -- The section `t` is the translate of `s` at the universal point `id : D → D`; naturality in
  -- the value algebra gives every other point.
  let S := h.vectorPointsExtension s hs (CommAlgCat.of R D)
  let x : WithConv (E →ₐ[R] D) :=
    S.inl (Multiplicative.ofAdd (Comodule.pointCochain (Module.Dual R P) (AlgHom.id R D) a)) *
      toConv s
  refine ⟨x.ofConv, ?_, fun A g ↦ ?_⟩
  · have hx : S.rightHom x = toConv (AlgHom.id R D) := by
      rw [map_mul, S.rightHom_inl, one_mul]
      simp [S, hs]
    simpa [S] using congrArg ofConv hx
  · have hg : AlgHom.mapValue g.ofConv x = toConv (g.ofConv.comp x.ofConv) :=
      AlgHom.mapValue_apply _ _
    rw [← hg, map_mul, vectorPointsExtension_inl, ← BialgHom.mapDomain_mapValue_apply,
      AdditiveGroup.mapValue_tensorPointsMulEquiv, Comodule.rTensor_pointCochain, AlgHom.comp_id,
      AlgHom.mapValue_apply, ofConv_toConv]

/-- The regular factor set of a section of a vector extension that is a morphism of group
schemes vanishes. -/
theorem vectorFactorSet_toAlgHom_eq_zero {σ : E ⟶ D} (hσ : p ≫ σ = 𝟙 D) :
    h.vectorFactorSet σ.hom.toAlgHom (toAlgHom_comp_eq_id_of_comp_eq_id hσ) = 0 := by
  let B := CommAlgCat.of R (D ⊗[R] D)
  -- The point map of `σ` is multiplicative, so its factor set is trivial on every pair of points.
  have hmul : ∀ g j : WithConv (D →ₐ[R] B),
      GroupExtension.factorSetFun (h.vectorPointsSection σ.hom.toAlgHom
        (toAlgHom_comp_eq_id_of_comp_eq_id hσ) B) (g, j) = 1 :=
    (GroupExtension.Section.factorSetFun_eq_one_iff _).mpr fun g j ↦ by
      simp only [vectorPointsSection_apply, ← BialgHom.mapDomain_apply σ.hom, map_mul]
  apply Comodule.pointTwoCochain_include_injective (Module.Dual R P)
  rw [map_zero, h.pointTwoCochain_vectorFactorSet _ _ B, hmul, toAdd_one]

variable [Comodule R D (Module.Dual R P)]
  (hconj : ∀ (A : CommAlgCat.{u} R) (e : WithConv (E →ₐ[R] A)) (x : A ⊗[R] Module.Dual R P),
    e * BialgHom.mapDomain i.hom
        (AdditiveGroup.tensorPointsMulEquiv P A (Multiplicative.ofAdd x)) * e⁻¹ =
      BialgHom.mapDomain i.hom (AdditiveGroup.tensorPointsMulEquiv P A (Multiplicative.ofAdd
        (Comodule.endOfPoint (Module.Dual R P) (BialgHom.mapDomain p.hom e).ofConv x))))

include h hconj

/-- The linearity of conjugation on the kernel, stated without reference to a section, gives the
conjugation hypothesis of
`TauCeti.CommHopfAlgCat.IsShortExact.hochschildDifferential_vectorFactorSet` for the point
extensions of every regular section. -/
theorem conjAct_vectorPointsExtension (s : E →ₐ[R] D)
    (hs : s.comp p.hom.toAlgHom = AlgHom.id R D) (A : CommAlgCat.{u} R)
    (e : WithConv (E →ₐ[R] A)) (x : A ⊗[R] Module.Dual R P) :
    (h.vectorPointsExtension s hs A).conjAct e (Multiplicative.ofAdd x) =
      Multiplicative.ofAdd (Comodule.endOfPoint (Module.Dual R P)
        ((h.vectorPointsExtension s hs A).rightHom e).ofConv x) := by
  apply (h.vectorPointsExtension s hs A).inl_injective
  rw [GroupExtension.inl_conjAct_comm, vectorPointsExtension_inl, vectorPointsExtension_inl,
    vectorPointsExtension_rightHom]
  exact hconj A e x

/-- **Change of regular section.** If a regular section `t` of a vector extension is the
translate of a regular section `s` by a regular one-cochain `a`, that is `t(g) = a(g) s(g)` on the
points `g` of the quotient over every commutative algebra, then the factor set of `t` is the
factor set of `s` plus the coboundary of `a`. -/
theorem vectorFactorSet_eq_add_hochschildDifferential_of_mapDomain_mul_eq {s t : E →ₐ[R] D}
    (hs : s.comp p.hom.toAlgHom = AlgHom.id R D) (ht : t.comp p.hom.toAlgHom = AlgHom.id R D)
    (a : Module.Dual R P ⊗[R] D)
    (ha : ∀ (A : CommAlgCat.{u} R) (g : WithConv (D →ₐ[R] A)),
      BialgHom.mapDomain i.hom (AdditiveGroup.tensorPointsMulEquiv P A
          (Multiplicative.ofAdd (Comodule.pointCochain (Module.Dual R P) g.ofConv a))) *
        toConv (g.ofConv.comp s) = toConv (g.ofConv.comp t)) :
    h.vectorFactorSet t ht =
      h.vectorFactorSet s hs + Comodule.hochschildDifferential R D (Module.Dual R P) 1 a := by
  let B := CommAlgCat.of R (D ⊗[R] D)
  apply Comodule.pointTwoCochain_include_injective (Module.Dual R P)
  rw [← h.factorSetFun_gauge_pointCochain s hs (h.conjAct_vectorPointsExtension hconj s hs) a B
    (toConv (Algebra.TensorProduct.includeLeft (S := R)))
    (toConv Algebra.TensorProduct.includeRight), h.pointTwoCochain_vectorFactorSet t ht B]
  -- The points of `t` are the gauge of the points of `s`, so the two factor sets have the same
  -- image in the extension.
  refine congrArg Multiplicative.toAdd ((h.vectorPointsExtension s hs B).inl_injective ?_)
  rw [GroupExtension.inl_factorSetFun, vectorPointsExtension_inl,
    ← h.vectorPointsExtension_inl t ht, GroupExtension.inl_factorSetFun]
  simp only [GroupExtension.Section.gauge_apply, vectorPointsExtension_inl,
    vectorPointsSection_apply, ha]

/-- **The factor sets of the regular sections of a vector extension form one cohomology class.**
A regular two-cochain `c` is the factor set of some regular section exactly when it differs from
the factor set of a given regular section `s` by a coboundary. -/
theorem exists_vectorFactorSet_eq_iff {s : E →ₐ[R] D}
    (hs : s.comp p.hom.toAlgHom = AlgHom.id R D) (c : (Module.Dual R P ⊗[R] D) ⊗[R] D) :
    (∃ (t : E →ₐ[R] D) (ht : t.comp p.hom.toAlgHom = AlgHom.id R D),
        h.vectorFactorSet t ht = c) ↔
      ∃ a : Module.Dual R P ⊗[R] D,
        c = h.vectorFactorSet s hs +
          Comodule.hochschildDifferential R D (Module.Dual R P) 1 a := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨a, ha⟩ := h.exists_mapDomain_mul_eq_of_comp_eq_id hs ht
    exact ⟨a, h.vectorFactorSet_eq_add_hochschildDifferential_of_mapDomain_mul_eq hconj hs ht a ha⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨t, ht, ha⟩ := h.exists_comp_eq_id_and_mapDomain_mul_eq hs a
    exact ⟨t, ht,
      h.vectorFactorSet_eq_add_hochschildDifferential_of_mapDomain_mul_eq hconj hs ht a ha⟩

/-- If changing a regular section `s` by a regular one-cochain `a` gives the points of a
group-scheme section, then the factor set of `s` is the coboundary of `-a`. -/
private theorem vectorFactorSet_add_d_eq_zero (s : E →ₐ[R] D)
    (hs : s.comp p.hom.toAlgHom = AlgHom.id R D) {σ : E ⟶ D} (hσ : p ≫ σ = 𝟙 D)
    (a : Module.Dual R P ⊗[R] D)
    (ha : ∀ (A : CommAlgCat.{u} R) (g : WithConv (D →ₐ[R] A)),
      BialgHom.mapDomain i.hom (AdditiveGroup.tensorPointsMulEquiv P A
          (Multiplicative.ofAdd (Comodule.pointCochain (Module.Dual R P) g.ofConv a))) *
        toConv (g.ofConv.comp s) = BialgHom.mapDomain σ.hom g) :
    h.vectorFactorSet s hs + Comodule.hochschildDifferential R D (Module.Dual R P) 1 a = 0 :=
  (h.vectorFactorSet_eq_add_hochschildDifferential_of_mapDomain_mul_eq hconj hs
    (toAlgHom_comp_eq_id_of_comp_eq_id hσ) a fun A g ↦
      (ha A g).trans (BialgHom.mapDomain_apply σ.hom g)).symm.trans
    (h.vectorFactorSet_toAlgHom_eq_zero hσ)

/-- A vector extension splits as group schemes exactly when the regular factor set of a regular
section `s` is a coboundary. -/
theorem exists_comp_eq_id_iff_exists_d_eq_vectorFactorSet (s : E →ₐ[R] D)
    (hs : s.comp p.hom.toAlgHom = AlgHom.id R D) :
    (∃ σ : E ⟶ D, p ≫ σ = 𝟙 D) ↔
      ∃ b : Module.Dual R P ⊗[R] D,
        Comodule.hochschildDifferential R D (Module.Dual R P) 1 b = h.vectorFactorSet s hs := by
  refine ⟨fun ⟨σ, hσ⟩ ↦ ?_, fun ⟨b, hb⟩ ↦ ⟨_, h.comp_correctedVectorSection s hs
    (h.conjAct_vectorPointsExtension hconj s hs) b hb⟩⟩
  obtain ⟨a, ha⟩ :=
    h.exists_mapDomain_mul_eq_of_comp_eq_id hs (toAlgHom_comp_eq_id_of_comp_eq_id hσ)
  refine ⟨-a, ?_⟩
  rw [map_neg]
  exact neg_eq_of_add_eq_zero_left (h.vectorFactorSet_add_d_eq_zero hconj s hs hσ a
    fun A g ↦ (ha A g).trans (BialgHom.mapDomain_apply _ _).symm)

/-- Two group-scheme sections `σ` and `τ` of a vector extension differ by a regular one-cocycle
`a`: `τ(g) = a(g) σ(g)` on the points `g` of the quotient over every commutative algebra. -/
theorem exists_d_eq_zero_of_comp_eq_id {σ τ : E ⟶ D} (hσ : p ≫ σ = 𝟙 D)
    (hτ : p ≫ τ = 𝟙 D) :
    ∃ a : Module.Dual R P ⊗[R] D, Comodule.hochschildDifferential R D (Module.Dual R P) 1 a = 0 ∧
      ∀ (A : CommAlgCat.{u} R) (g : WithConv (D →ₐ[R] A)),
        BialgHom.mapDomain i.hom (AdditiveGroup.tensorPointsMulEquiv P A
            (Multiplicative.ofAdd (Comodule.pointCochain (Module.Dual R P) g.ofConv a))) *
          BialgHom.mapDomain σ.hom g = BialgHom.mapDomain τ.hom g := by
  have hs := toAlgHom_comp_eq_id_of_comp_eq_id hσ
  obtain ⟨a, ha⟩ :=
    h.exists_mapDomain_mul_eq_of_comp_eq_id hs (toAlgHom_comp_eq_id_of_comp_eq_id hτ)
  -- The factor set of `σ` is `-d 0 = 0`, since `σ` is itself a group-scheme section.
  have hσ₀ := h.vectorFactorSet_add_d_eq_zero hconj _ hs hσ 0 fun A g ↦ by
    simp only [map_zero, ofAdd_zero, map_one, one_mul, BialgHom.mapDomain_apply σ.hom]
  have ha' (A : CommAlgCat.{u} R) (g : WithConv (D →ₐ[R] A)) :=
    (ha A g).trans (BialgHom.mapDomain_apply τ.hom g).symm
  have hτ₀ := h.vectorFactorSet_add_d_eq_zero hconj _ hs hτ a ha'
  rw [map_zero, add_zero] at hσ₀
  rw [hσ₀, zero_add] at hτ₀
  refine ⟨a, hτ₀, fun A g ↦ ?_⟩
  rw [BialgHom.mapDomain_apply σ.hom g]
  exact ha' A g

omit h in
/-- If a group-scheme section `σ` and a section `τ` of a vector extension differ by the coboundary
`g ↦ g • v - v` of some `v ∈ P*`, then `τ` is the conjugate of `σ` by the rational point
`x = i(-v)` of the kernel: on the points over every commutative algebra,
`τ(g) = x σ(g) x⁻¹`. -/
theorem mapDomain_eq_conj_of_mapDomain_mul_eq {σ τ : E ⟶ D} (hσ : p ≫ σ = 𝟙 D)
    (v : Module.Dual R P)
    (ha : ∀ (A : CommAlgCat.{u} R) (g : WithConv (D →ₐ[R] A)),
      BialgHom.mapDomain i.hom (AdditiveGroup.tensorPointsMulEquiv P A
          (Multiplicative.ofAdd (Comodule.pointCochain (Module.Dual R P) g.ofConv
            (Comodule.hochschildDifferential R D (Module.Dual R P) 0 v)))) *
        BialgHom.mapDomain σ.hom g = BialgHom.mapDomain τ.hom g)
    (A : CommAlgCat.{u} R) (g : WithConv (D →ₐ[R] A)) :
    BialgHom.mapDomain τ.hom g =
      AlgHom.mapValue (Algebra.ofId R A) (BialgHom.mapDomain i.hom
          (AdditiveGroup.tensorPointsMulEquiv P (CommAlgCat.of R R)
            (Multiplicative.ofAdd (-((1 : R) ⊗ₜ[R] v))))) *
        BialgHom.mapDomain σ.hom g *
      (AlgHom.mapValue (Algebra.ofId R A) (BialgHom.mapDomain i.hom
          (AdditiveGroup.tensorPointsMulEquiv P (CommAlgCat.of R R)
            (Multiplicative.ofAdd (-((1 : R) ⊗ₜ[R] v))))))⁻¹ := by
  let inl (A : CommAlgCat.{u} R) : Multiplicative (A ⊗[R] Module.Dual R P) →*
      WithConv (E →ₐ[R] A) :=
    (BialgHom.mapDomain i.hom).comp (AdditiveGroup.tensorPointsMulEquiv P A).toMonoidHom
  have hx : AlgHom.mapValue (Algebra.ofId R A) (BialgHom.mapDomain i.hom
      (AdditiveGroup.tensorPointsMulEquiv P (CommAlgCat.of R R)
        (Multiplicative.ofAdd (-((1 : R) ⊗ₜ[R] v))))) =
        inl A (Multiplicative.ofAdd (-((1 : A) ⊗ₜ[R] v))) := by
    simp only [inl, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      ← BialgHom.mapDomain_mapValue_apply, AdditiveGroup.mapValue_tensorPointsMulEquiv, map_neg,
      LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one]
  -- Linearity of conjugation moves `σ(g)` past the kernel point `i(v)`.
  have hc : inl A (Multiplicative.ofAdd ((1 : A) ⊗ₜ[R] v)) =
      (BialgHom.mapDomain σ.hom g)⁻¹ * inl A (Multiplicative.ofAdd
        (Comodule.endOfPoint (Module.Dual R P) g.ofConv ((1 : A) ⊗ₜ[R] v))) *
          BialgHom.mapDomain σ.hom g := by
    have hpσ : BialgHom.mapDomain p.hom (BialgHom.mapDomain σ.hom g) = g := by
      rw [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, ← _root_.CommHopfAlgCat.hom_comp, hσ,
        hom_id_eq_bialgHom_id, BialgHom.mapDomain_id, MonoidHom.id_apply]
    have hconjσ := hconj A (BialgHom.mapDomain σ.hom g) ((1 : A) ⊗ₜ[R] v)
    rw [hpσ] at hconjσ
    simp only [inl, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← hconjσ]
    group
  have hinv : (inl A (Multiplicative.ofAdd (-((1 : A) ⊗ₜ[R] v))))⁻¹ =
      inl A (Multiplicative.ofAdd ((1 : A) ⊗ₜ[R] v)) := by
    rw [← map_inv, ← ofAdd_neg, neg_neg]
  rw [hx, hinv, hc, ← ha, Comodule.pointCochain_hochschildDifferential_zero, sub_eq_neg_add,
    ofAdd_add]
  simp only [inl, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_mul]
  group

/-- If every regular one-cocycle is a coboundary, any two group-scheme sections `σ` and `τ` of a
vector extension are conjugate by a single rational point `x` of the kernel: on the points over
every commutative algebra, `τ(g) = x σ(g) x⁻¹`. -/
theorem exists_mapDomain_eq_conj_of_comp_eq_id
    (hH1 : ∀ a : Module.Dual R P ⊗[R] D,
      Comodule.hochschildDifferential R D (Module.Dual R P) 1 a = 0 →
      ∃ v : Module.Dual R P, Comodule.hochschildDifferential R D (Module.Dual R P) 0 v = a)
    {σ τ : E ⟶ D} (hσ : p ≫ σ = 𝟙 D) (hτ : p ≫ τ = 𝟙 D) :
    ∃ x : WithConv (E →ₐ[R] R), BialgHom.mapDomain p.hom x = 1 ∧
      ∀ (A : CommAlgCat.{u} R) (g : WithConv (D →ₐ[R] A)),
        BialgHom.mapDomain τ.hom g = AlgHom.mapValue (Algebra.ofId R A) x *
          BialgHom.mapDomain σ.hom g * (AlgHom.mapValue (Algebra.ofId R A) x)⁻¹ := by
  obtain ⟨a, ha₀, ha⟩ := h.exists_d_eq_zero_of_comp_eq_id hconj hσ hτ
  obtain ⟨v, rfl⟩ := hH1 a ha₀
  exact ⟨_, (h.ker_mapPointsFunctor_app_eq_range (CommAlgCat.of R R)).ge ⟨_, rfl⟩,
    mapDomain_eq_conj_of_mapDomain_mul_eq hconj hσ v ha⟩

end Ring

section Field

variable {k : Type u} [Field k] {D E : _root_.CommHopfAlgCat.{u} k}
  {P : Type u} [AddCommGroup P] [Module k P] [FiniteDimensional k P]
  {p : D ⟶ E} {i : E ⟶ _root_.CommHopfAlgCat.of k (SymmetricAlgebra k P)}
  (h : IsShortExact p i) (hD : linearlyReductiveCommHopfAlgProperty k D)
  [Comodule k D (Module.Dual k P)]
  (hconj : ∀ (A : CommAlgCat.{u} k) (e : WithConv (E →ₐ[k] A)) (x : A ⊗[k] Module.Dual k P),
    e * BialgHom.mapDomain i.hom
        (AdditiveGroup.tensorPointsMulEquiv P A (Multiplicative.ofAdd x)) * e⁻¹ =
      BialgHom.mapDomain i.hom (AdditiveGroup.tensorPointsMulEquiv P A (Multiplicative.ofAdd
        (Comodule.endOfPoint (Module.Dual k P) (BialgHom.mapDomain p.hom e).ofConv x))))

include h hD hconj

/-- An extension of a linearly reductive affine group over a field by a vector group, on which
it acts linearly, splits as group schemes. -/
theorem exists_comp_eq_id_of_linearlyReductive : ∃ σ : E ⟶ D, p ≫ σ = 𝟙 D := by
  have hs := h.regularVectorSection_comp
  refine (h.exists_comp_eq_id_iff_exists_d_eq_vectorFactorSet hconj _ hs).mpr
    ⟨_, ((linearlyReductiveCommHopfAlgProperty_iff k D).mp
      hD).hochschildDifferential_signedContractLast_sweedlerIntegral_of_cocycle (Module.Dual k P) 1
        (h.hochschildDifferential_vectorFactorSet _ hs
          (h.conjAct_vectorPointsExtension hconj _ hs))⟩

/-- Any two splittings `σ` and `τ` of an extension of a linearly reductive affine group over a
field by a vector group, on which it acts linearly, are conjugate by a single rational point `x`
of the kernel: on the points over every commutative algebra, `τ(g) = x σ(g) x⁻¹`. -/
theorem exists_mapDomain_eq_conj_of_linearlyReductive {σ τ : E ⟶ D} (hσ : p ≫ σ = 𝟙 D)
    (hτ : p ≫ τ = 𝟙 D) :
    ∃ x : WithConv (E →ₐ[k] k), BialgHom.mapDomain p.hom x = 1 ∧
      ∀ (A : CommAlgCat.{u} k) (g : WithConv (D →ₐ[k] A)),
        BialgHom.mapDomain τ.hom g = AlgHom.mapValue (Algebra.ofId k A) x *
          BialgHom.mapDomain σ.hom g * (AlgHom.mapValue (Algebra.ofId k A) x)⁻¹ :=
  h.exists_mapDomain_eq_conj_of_comp_eq_id hconj (fun _ ha ↦
    ⟨_, ((linearlyReductiveCommHopfAlgProperty_iff k D).mp
      hD).hochschildDifferential_signedContractLast_sweedlerIntegral_of_cocycle (Module.Dual k P) 0
        ha⟩) hσ hτ

end Field

end TauCeti.CommHopfAlgCat.IsShortExact
